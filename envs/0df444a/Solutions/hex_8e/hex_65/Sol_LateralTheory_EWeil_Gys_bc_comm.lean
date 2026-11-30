-- Prove2me | solution 1 for LateralTheory.EWeil.Gys.bc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:40.170509+00:00
-- url     : https://prove2.me/submissions/8cba3481-9035-477f-9fb8-e1b8d3874319

import Definitions.hex_f1.hex_da.Def_Development_EtaleCohomology_WeilConjectures_FermatCount
import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys
namespace LateralTheory.EWeil.Gys
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P P' : Type 1} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup P'] [Module R M] [Module R N] [Module R P] [Module R P'] (f : M →ₗ[R] P) (g : P →ₗ[R] N)
    (f' : M →ₗ[R] P') (g' : P' →ₗ[R] N) (m r : ℕ) (h : ∀ x, g (f x) = m ^ r • g' (f' x)) (x : TensorProduct R A M) :
    g.baseChange A (f.baseChange A x) = (m : A) ^ r • g'.baseChange A (f'.baseChange A x) := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  induction x with
  | zero => simp
  | tmul a y => simp only [LinearMap.baseChange_tmul, h, TensorProduct.tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
end LateralTheory.EWeil.Gys
