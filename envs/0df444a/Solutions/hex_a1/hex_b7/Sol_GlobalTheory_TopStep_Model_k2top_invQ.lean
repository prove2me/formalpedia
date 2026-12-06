-- Prove2me | solution 1 for GlobalTheory.TopStep.Model.k2top_invQ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:53:08.834933+00:00
-- url     : https://prove2.me/submissions/6fe1007f-0b80-4310-8744-0a1acb575ff0

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_FramedForms_deco_smul
import Theorems.hex_54.hex_4e.Thm_GlobalTheory_FramedForms_fr_smul
import Theorems.hex_2d.hex_82.Thm_GlobalTheory_TopStep_Model_locTop_invQ
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_TopStep_Model_repY_intQ
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
end GlobalTheory.TopStep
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}
theorem solution (hm : R.m = m2 + 2) (hc : cst.Ok) (hD : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (c : TopDepth R cst.M) {T : ChTh W sel mu u m2} (hT : TameFr T.top)
    (κ : GLQ X.E (R.N R.m) (QE sel (mu : Chr X.F X.E X.K))) (hκ : ∀ P, κ P ∈ prinCong _ P.1 c.1)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : TopPt R sel mu u) :
    topDegreeKTwo W Ch sel mu cst T p Y (((1, 1, κ) : UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) _) • p') =
      topDegreeKTwo W Ch sel mu cst T p Y p' := by
  classical
  set a : UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) _ := (1, 1, κ) with ha
  have hdeco : (a • p').deco = p'.deco := by
    rw [GlobalTheory.FramedForms.deco_smul]
    exact one_smul _ _
  let κ' : GLQ X.E (R.N R.m) (rowSG Pr sel mu) := fun P =>
    if h : P.1 ∈ Pr.vGs then 1 else (κ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩)⁻¹
  have hfr : frsF sel mu (a • p') = fun P => frsF sel mu p' P * (κ' P).1 := by
    funext P
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [frsF, dif_pos h, κ', hdeco, OneMemClass.coe_one, mul_one]
    · simp only [frsF, dif_neg h, κ', GlobalTheory.FramedForms.fr_smul, ha, OneMemClass.coe_one, one_mul]
  have hred : ∀ P : rowSG Pr sel mu, redGL _ P.1 (κ' P) = 1 := by
    intro P
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [κ', dif_pos h, map_one]
    · simp only [κ', dif_neg h, map_inv]
      have hk := hκ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩
      exact inv_eq_one.2 (redGL_of_prinCong (n := R.N R.m) (P := P.1) c.pos hk)
  have hX : ∀ (hY : Y ∈ ybSet sel mu cst p.deco.1.N) x,
      XiTop Ch sel mu cst m2 p Y (a • p') x = XiTop Ch sel mu cst m2 p Y p' x := by
    intro hY x
    unfold XiTop
    rw [hdeco, hfr]
    congr 1
    refine Finset.prod_congr rfl fun P _ => ?_
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [κ', dif_pos h, OneMemClass.coe_one, mul_one]
    · simp only [κ', dif_neg h]
      set k := κ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩ with hk
      have e : inFr (frsF sel mu p P) (frsF sel mu p' P * (k⁻¹).1) x =
          k.1.toLinearMap ∘ₗ inFr (frsF sel mu p P) (frsF sel mu p' P) x := by
        apply LinearMap.ext
        intro v
        simp only [inFr, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [LinearEquiv.symm_apply_eq, LinearEquiv.mul_apply]
        show _ = frsF sel mu p' P (k.1.symm (k.1 _))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rw [e]
      have hkm : k ∈ prinCong (R.N R.m) P.1 c.1 := hκ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩
      exact locTop_invQ (P := P) (κ := k) hm hc h (hD P h) c hkm _ (repY_intQ p hY h)
  unfold topDegreeKTwo
  split_ifs with hY
  · rw [hfr, hdeco]
    unfold kerOf
    congr 1
    funext x
    rw [hX hY x, hT p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') _ x κ' ⟨p.deco.2.lat, p.deco.2.uni⟩
      ⟨p'.deco.2.lat, p'.deco.2.uni⟩ hred]
  · rfl
