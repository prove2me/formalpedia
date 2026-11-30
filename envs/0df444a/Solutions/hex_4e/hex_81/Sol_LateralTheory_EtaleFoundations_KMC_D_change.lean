-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.KMC.D_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:35:03.911505+00:00
-- url     : https://prove2.me/submissions/eda3046e-0381-4335-a44d-232cd200a104

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_8f.hex_1c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainExistsOfNaturalEvaluation
import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_b8.hex_ef.Def_Development_EtaleCohomology_TateTwists_KumMulCocPf
import Theorems.hex_d6.hex_ac.Thm_LateralTheory_EtaleFoundations_KMC_loc_mono
import Theorems.hex_46.hex_57.Thm_LateralTheory_EtaleFoundations_KMC_loc_bind
import Theorems.hex_55.hex_28.Thm_LateralTheory_EtaleFoundations_KMC_umap_comp
import Theorems.hex_2e.hex_b0.Thm_LateralTheory_EtaleFoundations_KMC_kumT_pow
import Theorems.hex_e2.hex_14.Thm_LateralTheory_EtaleFoundations_KMC_D_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.KMC
variable (q : ℕ)
namespace LateralTheory.EtaleFoundations.KMC
theorem _root_.solution (hk : IsKum q (kumT q)) (hp : EtalePrimitiveRootsExistLocally) (hs : EtaleSheafSectionsSeparatedAndGlue) [NeZero q]
    {V : Scheme.{0}} (hq : IsUnit (q : Γ(V, ⊤))) (a a' b : (Γ(V, ⊤))ˣ) (h : a' ^ q = a ^ q) :
    D q V a' b = D q V a b := by
  apply (hs _ _ V).1
  set c := a' * a⁻¹ with hcdef
  have hc : c ^ q = 1 := by rw [hcdef, mul_pow, h, inv_pow, mul_inv_cancel]
  have hac : a' = c * a := by rw [hcdef, inv_mul_cancel_right]
  refine loc_bind ((hp q V).1 hq) (fun W g hζ => ?_)
  obtain ⟨ζ⟩ := hζ
  refine loc_mono ((hp q W).2.2.1 ζ (g.appTop.hom c) (by rw [← map_pow, ← Units.val_pow_eq_pow_val, hc, Units.val_one, map_one])) (fun W' k hn => ?_)
  obtain ⟨n, hn⟩ := hn
  have hq' : IsUnit (q : Γ(V, ⊤)) := hq
  rw [D_res q hk (k ≫ g) hq, D_res q hk (k ≫ g) hq]
  simp only [umap_comp]
  set ζ'' : Prim q Γ(W', ⊤) := Prim.map k.appTop.hom ζ
  set A := Units.map k.appTop.hom.toMonoidHom (Units.map g.appTop.hom.toMonoidHom a)
  set A' := Units.map k.appTop.hom.toMonoidHom (Units.map g.appTop.hom.toMonoidHom a')
  set B := Units.map k.appTop.hom.toMonoidHom (Units.map g.appTop.hom.toMonoidHom b)
  have key : (A' : Γ(W', ⊤)) = ζ''.1 ^ n * A := by
    simp only [A, A', ζ'', Prim.map, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, hac,
      Units.val_mul, map_mul]
    rw [hn]
  unfold D
  rw [kumT_pow q hk ζ'' n (A * B) (A' * B) (by rw [Units.val_mul, Units.val_mul, key, mul_assoc]),
    kumT_pow q hk ζ'' n A A' key]
  abel
end LateralTheory.EtaleFoundations.KMC
