-- Prove2me | solution 1 for GlobalTheory.FinTrig.loc_chars
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:04:37.721126+00:00
-- url     : https://prove2.me/submissions/faa6a4c2-aa58-41aa-aafe-b17f36bce50d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_d8.hex_5b.Thm_GlobalTheory_FinTrig_chi_mem
import Theorems.hex_66.hex_58.Thm_GlobalTheory_FinTrig_dot_eq_vecFin
import Theorems.hex_cb.hex_a6.Thm_GlobalTheory_FinTrig_exists_of_mem_TP
import Theorems.hex_71.hex_a6.Thm_GlobalTheory_FinTrig_fst_eq_zero
import Theorems.hex_0a.hex_91.Thm_GlobalTheory_FinTrig_good_of_mem
import Theorems.hex_93.hex_f3.Thm_GlobalTheory_FinTrig_isOpen_lev
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FinTrig_lev_zero
import Theorems.hex_5c.hex_2b.Thm_GlobalTheory_FinTrig_one_mem_TP
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_FinTrig_prod_mem_TP
import Theorems.hex_74.hex_db.Thm_GlobalTheory_FinTrig_sep_char
import Theorems.hex_ab.hex_a8.Thm_GlobalTheory_FinTrig_vecFin_add
import Theorems.hex_28.hex_94.Thm_GlobalTheory_FinTrig_vecFin_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem exists_sep (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (d : 𝓞 F) (a : κ → FiniteAdeleRing (𝓞 F) F)
    (ha : ¬ Lev d a) : ∃ q ∈ (Q0 : Set (κ → AF F)), ψ (vecFin a ⬝ᵥ q) ≠ 1 ∧
      ∀ u, Lev d u → ψ (vecFin u ⬝ᵥ q) = 1 := by
  classical
  simp only [Lev, not_forall] at ha
  obtain ⟨i, hi⟩ := ha
  obtain ⟨s, hs1, hs2⟩ := sep_char ψ hψ _ hi
  set c : AF F := ((0 : InfiniteAdeleRing F), algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹ * s))
  have key : ∀ u : κ → FiniteAdeleRing (𝓞 F) F, vecFin u ⬝ᵥ Pi.single i c =
      ((0 : InfiniteAdeleRing F), algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹) * u i *
        algebraMap F (FiniteAdeleRing (𝓞 F) F) s) := by
    intro u
    rw [dotProduct_single]
    refine Prod.ext (show (0 : InfiniteAdeleRing F) * 0 = 0 from mul_zero _) ?_
    show u i * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹ * s) = _
    rw [map_mul]; ring
  refine ⟨Pi.single i c, fun j => ?_, ?_, fun u hu => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]; exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
    · rw [Pi.single_eq_of_ne hj]; exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  · rw [key]; exact hs1
  · rw [key]; exact hs2 _ (hu i)
end GlobalTheory.FinTrig
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ Φ ∈ schA F κ, ∀ y : κ → AF F, (∀ z, At (evI F) z → Φ (y + z) = 0) →
    ∃ (s : Finset (κ → AF F)) (c : (κ → AF F) → ℂ), (∀ q ∈ s, ∀ i, evI F (q i) = 0) ∧
      ∑ q ∈ s, c q * ψ (y ⬝ᵥ q) = 1 ∧ ∀ x, (∑ q ∈ s, c q * ψ (x ⬝ᵥ q)) * Φ x = 0 := by
  intro F _ _ κ _ ψ hψ Φ hΦ y hy
  classical
  obtain ⟨d, hd, T, hT, h0, hinv⟩ := good_of_mem hΦ
  set yf : κ → FiniteAdeleRing (𝓞 F) F := fun i => (y i).2 with hyf
  set C := T ∩ {z | Lev d (z - yf)}ᶜ with hCdef
  have hC : IsCompact C := hT.inter_right (isOpen_lev d yf).isClosed_compl
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun a => {z | Lev d (z - a)})
    (fun a _ => (isOpen_lev d a).mem_nhds (by simp only [Set.mem_setOf_eq, sub_self]; exact lev_zero d))
  have hsep : ∀ a ∈ C, ∃ q ∈ (Q0 : Set (κ → AF F)), ψ (vecFin (a - yf) ⬝ᵥ q) ≠ 1 ∧
      ∀ u, Lev d u → ψ (vecFin u ⬝ᵥ q) = 1 := fun a ha => exists_sep ψ hψ d (a - yf) ha.2
  choose! q hq0 hq1 hq2 using hsep
  set c : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ := fun a => ψ (vecFin (a - yf) ⬝ᵥ q a) with hc
  set φ : (κ → FiniteAdeleRing (𝓞 F) F) → (κ → AF F) → ℂ := fun a =>
    (1 - c a)⁻¹ • (ψ (-(y ⬝ᵥ q a)) • chi ψ (q a) - c a • 1) with hφ
  have hφx : ∀ a ∈ C, ∀ x, φ a x = (1 - c a)⁻¹ * (ψ (vecFin ((fun i => (x i).2) - yf) ⬝ᵥ q a) - c a) := by
    intro a ha x
    have e1 : ψ (-(y ⬝ᵥ q a)) * ψ (x ⬝ᵥ q a) = ψ (vecFin ((fun i => (x i).2) - yf) ⬝ᵥ q a) := by
      rw [← AddChar.map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct, dot_eq_vecFin (hq0 a ha)]
      rfl
    simp only [hφ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, chi, Pi.one_apply, mul_one]
    rw [e1]
  have hφmem : ∀ a ∈ t, φ a ∈ TP ψ := fun a ha =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (chi_mem ψ (hq0 a (htC a ha))))
      (Submodule.smul_mem _ _ (one_mem_TP ψ)))
  obtain ⟨s, cc, hs, hP⟩ := exists_of_mem_TP ψ (prod_mem_TP ψ t φ hφmem)
  refine ⟨s, cc, hs, ?_, fun x => ?_⟩
  · rw [← hP y, Finset.prod_apply]
    refine Finset.prod_eq_one fun a ha => ?_
    rw [hφx a (htC a ha)]
    have e0 : (fun i => (y i).2) - yf = 0 := sub_self _
    have hne : 1 - c a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq1 a (htC a ha)))
    rw [e0, vecFin_zero, zero_dotProduct, AddChar.map_zero_eq_one, inv_mul_cancel₀ hne]
  · rw [← hP x, Finset.prod_apply]
    by_cases hxT : (fun i => (x i).2) ∈ T
    · by_cases hL : Lev d ((fun i => (x i).2) - yf)
      · set z : κ → AF F := fun i => (((x i).1 - (y i).1 : InfiniteAdeleRing F), (0 : FiniteAdeleRing (𝓞 F) F)) with hz
        have hzA : At (evI F) z := by
          intro u hu
          have h1 := fst_eq_zero hu
          funext i
          show u * z i = 0
          exact Prod.ext (show u.1 * ((x i).1 - (y i).1) = 0 by rw [h1, zero_mul])
            (show u.2 * (0 : FiniteAdeleRing (𝓞 F) F) = 0 from mul_zero _)
        have e2 : (fun i => (x i).2 - ((y + z) i).2) = (fun i => (x i).2) - yf := by
          funext i
          show (x i).2 - ((y i).2 + 0) = (x i).2 - (y i).2
          rw [add_zero]
        have e3 := hinv x (y + z) (fun i => (add_sub_cancel (y i).1 (x i).1).symm) (by rw [e2]; exact hL)
        rw [e3, hy z hzA, mul_zero]
      · have hxC : (fun i => (x i).2) ∈ C := ⟨hxT, hL⟩
        obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (hcov hxC)
        rw [Finset.prod_eq_zero hat, zero_mul]
        rw [hφx a (htC a hat)]
        have e : (fun i => (x i).2) - yf = ((fun i => (x i).2) - a) + (a - yf) := (sub_add_sub_cancel _ _ _).symm
        rw [e, vecFin_add, add_dotProduct, AddChar.map_add_eq_mul, hq2 a (htC a hat) _ hxa, one_mul, sub_self,
          mul_zero]
    · rw [h0 x hxT, mul_zero]
