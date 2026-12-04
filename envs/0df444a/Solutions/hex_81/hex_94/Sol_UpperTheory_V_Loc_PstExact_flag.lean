-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:29.729903+00:00
-- url     : https://prove2.me/submissions/3e906dfe-d018-4cca-b398-e45fe8a7905b

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_69.hex_3d.Thm_UpperTheory_V_Loc_PstExact_charPol_equiv
import Theorems.hex_1f.hex_98.Thm_UpperTheory_V_Loc_PstExact_tri
import Theorems.hex_4b.hex_9d.Thm_UpperTheory_V_Loc_PstExact_charPol_model
import Theorems.hex_2e.hex_1b.Thm_UpperTheory_V_Loc_PstExact_exists_diag
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_3b.hex_35.Thm_GlobalTheory_ConjLocal_exists_conj_model
import Theorems.hex_f5.hex_e1.Thm_GlobalTheory_ConjLocal_local_conj
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_ca.hex_75.Thm_GlobalTheory_T_isPotentiallySemistable_coefficientField_enlarge
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_WeilDeligne_Unram_exists_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
include T
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution {n : ℕ} (r : ↥(Dec (F := E) A) →* GL (Fin n) (Om l))
    (c : Fin n → ↥(Dec (F := E) A) →* GL (Fin 1) (Om l)) (M : GL (Fin n) (Om l))
    (hr : ∀ g i j, j < i → (M * r g * M⁻¹).val i j = 0) (hc : ∀ g i, (M * r g * M⁻¹).val i i = (c i g).val 0 0) :
    (∀ τ J (J' : Fin n → Multiset ℤ), IsJumpsAt P Bw r τ J → (∀ i, IsJumpsAt P Bw (c i) τ (J' i)) → J = ∑ i, J' i) ∧
    (IsPstAt P Bw r → (∀ i, IsPstAt P Bw (c i)) ∧
      ∀ σ, (wdAt P ι Bw h hj r).charPol σ = ∏ i, (wdAt P ι Bw h hj (c i)).charPol σ) := by
  let r' : ↥(Dec (F := E) A) →* GL (Fin n) (Om l) := (MulAut.conj M).toMonoidHom.comp r
  have hr' : ∀ g, r' g = M * r g * M⁻¹ := fun _ => rfl
  have htri : ∀ {L : FinExt l} {r₂ : ↥(Dec (F := E) A) →* GL (Fin n) ↥L.1}, IsModel Bw r' L r₂ →
      ∀ g i j, j < i → (r₂ g).val i j = 0 := fun {L r₂} hm g i j hij => Subtype.ext (by
    have := hr g i j hij
    rw [← hr', ← hm.2] at this
    exact this)
  refine ⟨fun τ J J' hJ hJ' => ?_, fun ⟨L₁, r₁, hm₁, hV₁⟩ => ?_⟩
  · obtain ⟨L, r₂, hm, hd, τ₂, hτ, H⟩ :=
      (GlobalTheory.ConjLocal.local_conj l P E Ω O _ Bw n r r' M hr').2.2.2 τ J hJ
    obtain ⟨c₂, hm', hc₂⟩ := exists_diag Bw (r := r') hc hm
    ext a
    have := (tri T ι Bw h hj n r₂ c₂ (htri hm) hc₂).1 hd τ₂ a
    rw [← H, Finset.sum_congr rfl fun i _ => ((hJ' i).count_eq P (hm' i) hτ a).symm] at this
    rw [Multiset.count_sum']
    exact_mod_cast this
  · obtain ⟨L, hL, r₂, hm, e, he⟩ := GlobalTheory.ConjLocal.exists_conj_model M hr' hm₁
    obtain ⟨c₂, hm', hc₂⟩ := exists_diag Bw (r := r') hc hm
    have q₁ := GlobalTheory.T.isPotentiallySemistable_coefficientField_enlarge P Bw hL r₁ hV₁
    obtain ⟨q₂, H⟩ := charPol_equiv T ι Bw h hj e he q₁
    obtain ⟨q₃, H'⟩ := (tri T ι Bw h hj n r₂ c₂ (htri hm) hc₂).2 q₂
    refine ⟨fun i => ⟨L, c₂ i, hm' i, q₃ i⟩, fun σ => ?_⟩
    rw [charPol_model ι Bw h hj (hm₁.enlarge hL) q₁, H, H']
    exact Finset.prod_congr rfl fun i _ => (charPol_model ι Bw h hj (hm' i) (q₃ i) σ).symm
end UpperTheory.V.Loc.PstExact
