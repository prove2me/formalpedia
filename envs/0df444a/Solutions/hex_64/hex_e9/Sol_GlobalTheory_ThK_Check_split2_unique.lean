-- Prove2me | solution 1 for GlobalTheory.ThK.Check.split2_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:09:46.462249+00:00
-- url     : https://prove2.me/submissions/5bb960ce-7f1f-4a42-aacf-32be83bc2b36

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_ThK_Check_eq_zero_of_hasLaw
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Check
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
namespace GlobalTheory.ThK.Check
theorem _root_.solution {a a' : ℕ} (ha : a ≠ a') {W : Spc F E (a + a')} {H' : Plane E (a + a') d₁} {Y : Chars F E}
    {f fa fb ga gb : UA σ W.J → ℂ} (h : Split2 W₁ H' Y f fa fb) (h' : Split2 W₁ H' Y f ga gb)
    (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')) (hμ : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ) (h1 : μ 𝓕 = 1)
    {t : (AE F E)ˣ} {m : UA σ W.J} (hm : IsLevi (W₁ := W₁) H' t 1 m) (h0 : 0 < (absE F E t : ℝ)) (ht : (absE F E t : ℝ) ≠ 1) :
    fa = ga ∧ fb = gb := by
  have e : fa + fb = ga + gb := funext fun g => (h.1 μ 𝓕 hμ h𝓕 h1 g).trans (h'.1 μ 𝓕 hμ h𝓕 h1 g).symm
  have e' : fa - ga = gb - fb := by linear_combination e
  have la : HasLaw W₁ H' Y.α ((a' : ℝ) / 2) (fa - ga) := fun t m hm g => by
    rw [Pi.sub_apply, Pi.sub_apply, h.2.1 t m hm g, h'.2.1 t m hm g]; ring
  have lb : HasLaw W₁ H' Y.β ((a : ℝ) / 2) (fa - ga) := fun t m hm g => by
    rw [e', Pi.sub_apply, Pi.sub_apply, h.2.2 t m hm g, h'.2.2 t m hm g]; ring
  have hz : ((a' : ℝ) / 2) ≠ (a : ℝ) / 2 := fun k => ha (by exact_mod_cast (by linarith : (a : ℝ) = a'))
  have z := eq_zero_of_hasLaw H' hz la lb hm h0 ht
  exact ⟨sub_eq_zero.1 z, (sub_eq_zero.1 (e' ▸ z)).symm⟩
end GlobalTheory.ThK.Check
