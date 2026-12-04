-- Prove2me | solution 1 for GlobalTheory.GaussSeriesVacuum.chiLat_add_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:38:15.344685+00:00
-- url     : https://prove2.me/submissions/7018b5e1-02c4-44da-95b1-a3254df4d4ff

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefiniteStatement
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuum
import Theorems.hex_5e.hex_f0.Thm_GlobalTheory_GaussSeriesVacuum_fin_smul_of_fin
import Theorems.hex_18.hex_7d.Thm_GlobalTheory_GaussSeriesVacuum_quad_identity
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_12.hex_89.Thm_GlobalTheory_FinWeilO_fin_smul_fin
import Theorems.hex_72.hex_5c.Thm_GlobalTheory_FinWeilO_mem_latF
import Theorems.hex_02.hex_02.Thm_GlobalTheory_FinWeilO_real_smul_real
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_27.hex_ba.Thm_GlobalTheory_SplitScalar_symplO_real_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GaussSeriesVacuum
open GlobalTheory.HeisenbergGaussianSeries GlobalTheory.SplitScalar GlobalTheory.VacuumO
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
namespace GlobalTheory.GaussSeriesVacuum
theorem _root_.solution (hA : SelfDual (gamF ψ S T) (latF S T LS LT)) {w : 𝓞 D.host.E}
    (hw : w + GlobalTheory.FinWeil.sgO D w = 1) {u : XF S T} (hu : u ∈ latF S T LS LT) (x : WO S T) :
    phase ψ w u * (ψ (symplOH S T x u) * chiLat ψ S T LS LT w (x + u)) = chiLat ψ S T LS LT w x := by
  have e : (1 - realIdem D) • (x + (u : WO S T)) = (1 - realIdem D) • x + u := by
    rw [smul_add, fin_smul_of_fin u.fin]
  have e2 : symplOH S T x u = symplOH S T ((1 - realIdem D) • x) u := by
    have hdec : x = realIdem D • x + (1 - realIdem D) • x := by rw [← add_smul, add_sub_cancel, one_smul]
    conv_lhs => rw [hdec]
    rw [symplOH_add_left, symplOH, symplO_real_fin S T (real_smul_real x) u.fin, mul_zero, zero_add]
  rw [chiLat, chiLat, e, e2]
  have hy := fin_smul_fin x
  generalize (1 - realIdem D) • x = y at hy ⊢
  by_cases h : y ∈ latO S T LS LT fun _ => True
  · rw [if_pos h, if_pos (add_mem h hu)]
    have h0 : ψ (symplO S T (intA D w • y) u) = 1 :=
      (hA _).1 ((latF S T LS LT).smul_mem w (show XF.mk y hy ∈ latF S T LS LT from h)) u hu
    rw [phase, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, quad_identity hw, AddChar.map_add_eq_mul, h0,
      mul_one]
  · have h2 : y + (u : WO S T) ∉ latO S T LS LT fun _ => True := fun h' => h (by
      have h3 := sub_mem h' (mem_latF.1 hu)
      rwa [add_sub_cancel_right] at h3)
    rw [if_neg h, if_neg h2, mul_zero, mul_zero]
end GlobalTheory.GaussSeriesVacuum
