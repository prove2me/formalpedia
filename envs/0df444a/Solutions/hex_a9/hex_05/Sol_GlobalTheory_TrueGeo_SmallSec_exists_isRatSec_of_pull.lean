-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.exists_isRatSec_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:48:54.5505+00:00
-- url     : https://prove2.me/submissions/9b2060d0-3f9b-4936-a159-b220bd4fe44d

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
variable {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn}
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z] (j : Z ⟶ X)
    [IsPreimmersion j] (hη : j (genericPoint Z) ⤳ genericPoint X) {L : LB X}
    {r : (L.pull j).ι → Z.functionFieldˣ} (hr : IsRatSec (L.pull j) r) :
    ∃ r' : L.ι → X.functionFieldˣ, IsRatSec L r' ∧
      ∀ c : (L.pull j).ι, fnMap j hη (r' (c PUnit.unit)) = r c := by
  choose t ht using fun i : L.ι => fnMap_surjective j hη (r fun _ => i)
  have h0 (i : L.ι) : t i ≠ 0 := fun e => (r fun _ => i).ne_zero (by rw [← ht, e, map_zero])
  refine ⟨fun i => Units.mk0 _ (h0 i), fun i i' h => (fnMap j hη).injective ?_, fun c => ht _⟩
  have h₁ : genericPoint Z ∈ j ⁻¹ᵁ (L.U i ⊓ L.U i') := hη.mem_open (L.U i ⊓ L.U i').isOpen h
  have h₂ : genericPoint Z ∈ (L.pull j).U (fun _ => i) ⊓ (L.pull j).U (fun _ => i') :=
    ⟨Set.mem_iInter.2 fun _ => h₁.1, Set.mem_iInter.2 fun _ => h₁.2⟩
  have l : (L.pull j).U (fun _ => i) ⊓ (L.pull j).U (fun _ => i') ≤ j ⁻¹ᵁ (L.U i ⊓ L.U i') :=
    fun x hx => ⟨Set.mem_iInter.1 hx.1 PUnit.unit, Set.mem_iInter.1 hx.2 PUnit.unit⟩
  have e : (L.pull j).g (fun _ => i) (fun _ => i') = res l (pullU j _ (L.g i i')) := by
    change ∏ _k : PUnit, _ = _
    exact (Fintype.prod_unique _).trans (zpow_one _)
  rw [map_mul, Units.val_mk0, Units.val_mk0, ht, ht, fnMap_fnOf j hη h h₁, hr _ _ h₂, e]
  exact congrArg (· * _) (fnOf_resG l h₂ _)
end GlobalTheory.TrueGeo.SmallSec
