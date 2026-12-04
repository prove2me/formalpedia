-- Prove2me | solution 1 for GlobalTheory.EigenGerm.gs_div_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:04:39.82048+00:00
-- url     : https://prove2.me/submissions/a2d9d148-c74d-4b1c-9545-30a51e8548e6

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)
namespace GlobalTheory.EigenGerm
theorem _root_.solution {X Z : Scheme.{0}} {L : LB X} (f : X ⟶ X) {N q : ℕ} (k : ℕ) (j : L.ι)
    (mu : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 X, f] ![(N : ℤ), -1])) (σ : H0 L q)
    (hle : LB.wchart L ![𝟙 X, f] (fun _ => j) ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => j))
    (m : Γ(X, LB.wchart L ![𝟙 X, f] (fun _ => j))ˣ) (hm : m = mu.s (fun _ => j))
    (s : Γ(X, LB.wchart L ![𝟙 X, f] (fun _ => j)))
    (hs : s * m.val ^ k = (X.presheaf.map (homOfLE hle).op).hom (σ.f (fun _ => j)))
    (ψ : Z ⟶ X) (z : Z) (hz : ψ z ∈ LB.wchart L ![𝟙 X, f] (fun _ => j)) {J : (Z ⟶ X) → L.ι}
    (hJ : ∀ χ : Z ⟶ X, χ z ∈ L.U j → J χ = j) :
    sval σ ψ z J = gs ψ z (LB.wchart L ![𝟙 X, f] (fun _ => j)) s * (val mu ψ z J).val ^ k := by
  rw [sval_of σ ψ z J (fun _ => j) fun i => hJ _ (Set.mem_iInter.1 (hle hz) i),
    val_of mu ψ z J (fun _ => j) fun i => hJ _ (Set.mem_iInter.1 hz i), ← hm]
  refine (gs_res ψ z hle hz _).symm.trans ((congrArg (gs ψ z _) hs.symm).trans ?_)
  rw [gs_mul ψ z _ hz, ← Units.val_pow_eq_pow_val, gs_unit ψ z _ hz, map_pow, Units.val_pow_eq_pow_val]
end GlobalTheory.EigenGerm
