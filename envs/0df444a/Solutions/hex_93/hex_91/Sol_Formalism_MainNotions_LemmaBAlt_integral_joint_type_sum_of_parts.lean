-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.integral_joint_type_sum_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:14.58861+00:00
-- url     : https://prove2.me/submissions/cc526f00-6352-40c0-bbb0-fa73353e1354

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Theorems.hex_1c.hex_23.Thm_Formalism_MainNotions_LemmaBAlt_prin_lower
import Theorems.hex_5c.hex_25.Thm_Formalism_MainNotions_LemmaBAlt_domLE_refl
import Theorems.hex_ae.hex_b3.Thm_Formalism_MainNotions_LemmaBAlt_pp_down
import Theorems.hex_ec.hex_08.Thm_Formalism_MainNotions_LemmaBAlt_fracSub_top
import Theorems.hex_87.hex_af.Thm_Formalism_MainNotions_LemmaBAlt_pol_of_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_5a.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_charZero_of_prime
import Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b9.hex_55.Thm_Formalism_MainNotions_LemmaBAlt_joint_type_lattice_saturated
import Theorems.hex_1a.hex_03.Thm_Formalism_MainNotions_LemmaBAlt_pairPath_of_path


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h16 : PairedPathIndependence D) (hb : HJb D) (hc : HJc D) : IntegralJointTypeSum D := by
  intro p hp O _ _ _ S N r K _ _ LL B hK PP L hPPdef
  have hcz : CharZero O := Formalism.MainNotions.G.GLWeightTheory.dvr_charZero_of_prime S hp.out
  have hczK : CharZero (KK O) := Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_charZero_prime S hp.out
  have hPP : ∀ q ∈ PP, ∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2 := by
    intro q hq; rw [hPPdef] at hq; exact hq.1
  have hsat := joint_type_lattice_saturated D h16 p O S N r K LL B hK PP hPP
  obtain ⟨_, h16b⟩ := h16 O N r K LL B
  have hdown : ∀ x ∈ PP, ∀ q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ),
      (∃ b', ∃ P1 : PPath r N LL b', P1.mu = q.1) → (∃ b'', ∃ P2 : PPath K N LL b'', P2.mu = q.2) →
      (∀ i, DomLE (q.1 i) (x.1 i)) → (∀ i, DomLE (q.2 i) (x.2 i)) → q ∈ PP := by
    intro x hx q h1 h2 h3 h4
    rw [hPPdef] at hx ⊢
    exact pp_down D LL B hK L x.1 q.1 x.2 q.2 hx h1 h2 h3 h4
  have hpp : ∀ x ∈ PP, PairPath LL B x.1 x.2 := fun x hx => pairPath_of_path D LL B hK _ _ (hPP x hx)
  have hself : ∀ x ∈ PP, ∀ i, x.1 i ∈ prin (x.1 i) ∧ x.2 i ∈ prin (x.2 i) := by
    intro x hx i
    obtain ⟨b', b'', _, ⟨P1, h1⟩, ⟨P2, h2⟩⟩ := hpp x hx
    exact ⟨⟨h1 ▸ P1.dom i, domLE_refl _⟩, ⟨h2 ▸ P2.dom i, domLE_refl _⟩⟩
  have hprin := fun x : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) =>
    h16b (fun i => prin (x.1 i)) (fun i => prin (x.2 i)) (fun i => prin_lower _) (fun i => prin_lower _)
  have hW : ∀ x ∈ PP, (⨆ q ∈ {q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) |
        ∀ i, q.1 i ∈ prin (x.1 i) ∧ q.2 i ∈ prin (x.2 i)}, jointType (KK O) LL q.1 q.2) ≤
      ⨆ q ∈ PP, jointType (KK O) LL q.1 q.2 := by
    intro x hx
    refine iSup₂_le fun q hq => ?_
    by_cases h0 : jointType (KK O) LL q.1 q.2 = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨b', b'', hP1, hP2⟩ := hc (KK O) N r K LL q.1 q.2 h0
      exact le_iSup₂_of_le q (hdown x hx q ⟨b', hP1⟩ ⟨b'', hP2⟩ (fun i => (hq i).1.2) (fun i => (hq i).2.2)) le_rfl
  apply Set.Subset.antisymm
  · intro f hf
    have hf' : f ∈ XXZ O PP := hf
    show MvPolynomial.map (algebraMap O (KK O)) f ∈ ⨆ q ∈ PP, jointType (KK O) LL q.1 q.2
    unfold XXZ at hf'
    induction hf' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q, hq, I', I'', h1, h2, rfl⟩ := hg
      have h3 := (Set.ext_iff.1 (hprin q) (PsiPl O q.1 I' * PsiTan O q.2 I'')).2
        (Submodule.subset_span ⟨q.1, q.2, I', I'', hpp q hq, hself q hq, h1, h2, rfl⟩)
      exact hW q hq h3.2
    | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
    | add x y _ _ h1 h2 => rw [_root_.map_add]; exact Submodule.add_mem _ (h1 (by assumption)) (h2 (by assumption))
    | smul a x _ h => rw [map_smul']; exact Submodule.smul_mem _ _ (h (by assumption))
  · intro f hf
    have hf' : MvPolynomial.map (algebraMap O (KK O)) f ∈ ⨆ q ∈ PP, jointType (KK O) LL q.1 q.2 := hf
    have hle : (⨆ q ∈ PP, jointType (KK O) LL q.1 q.2) ≤ fracSub O (XXZ O PP) := by
      refine iSup₂_le fun q hq y hy => ?_
      obtain ⟨a, ha, f', -, e⟩ : y ∈ fracSub O (⊤ : Submodule O (MvPolynomial (Fin N × Fin (r + K)) O)) := by
        rw [fracSub_top]; exact Submodule.mem_top
      have hy' : MvPolynomial.map (algebraMap O (KK O)) f' ∈ jointType (KK O) LL q.1 q.2 := by
        rw [e]; exact Submodule.smul_mem _ _ hy
      have hpol : f' ∈ Pol O (r + K) B := pol_of_map B f' (hb (KK O) N r K LL B q.1 q.2 (hpp q hq) hy')
      have hin : MvPolynomial.map (algebraMap O (KK O)) f' ∈
          ⨆ q' ∈ {q' : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) |
            ∀ i, q'.1 i ∈ prin (q.1 i) ∧ q'.2 i ∈ prin (q.2 i)}, jointType (KK O) LL q'.1 q'.2 :=
        (le_iSup₂_of_le q (hself q hq) le_rfl : jointType (KK O) LL q.1 q.2 ≤ _) hy'
      have h3 := (Set.ext_iff.1 (hprin q) f').1 ⟨hpol, hin⟩
      refine ⟨a, ha, f', ?_, e⟩
      refine Submodule.span_le.2 ?_ h3
      rintro g ⟨nu, ka, I', I'', ⟨b', b'', _, hP1, hP2⟩, hmem, h1, h2, rfl⟩
      exact Submodule.subset_span ⟨(nu, ka), hdown q hq (nu, ka) ⟨b', hP1⟩ ⟨b'', hP2⟩
        (fun i => (hmem i).1.2) (fun i => (hmem i).2.2), I', I'', h1, h2, rfl⟩
    obtain ⟨a, ha, f', hf'', e⟩ := hle hf'
    rw [← map_smul'] at e
    have h5 := MvPolynomial.map_injective _ (IsFractionRing.injective O (KK O)) e
    exact hsat f a ha (h5 ▸ hf'')
end Formalism.MainNotions.LemmaBAlt
