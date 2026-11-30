-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UGen.dv_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:52:05.080592+00:00
-- url     : https://prove2.me/submissions/f3298aac-998d-4013-892e-70bd5319db0f

import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_bb.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrtFamDet
import Definitions.hex_84.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_InId0OfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_85.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_prod_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution (H : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) (s : ℕ) (hs : s ∈ S) {r : LetA O n}
    (hr : r ∈ W.AΔ) : Dv W H s ((∏ t ∈ S, ps W t ^ (k * H t)) * r) := by
  have hps := Formalism.MainNotions.UnusedSlot80.KL.ps_mem W (Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W)
  refine ⟨ps W s ^ ((k - 1) * H s) * (∏ t ∈ S.erase s, ps W t ^ (k * H t)) * r,
    W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (hps s) _)
      (W.AΔ.prod_mem fun t _ => W.AΔ.pow_mem (hps t) _)) hr, ?_⟩
  rw [← Finset.mul_prod_erase _ _ hs]
  have e : k * H s = H s + (k - 1) * H s := by
    have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk']
    ring
  rw [e, pow_add]; ring
end Formalism.MainNotions.UnusedSlot80.UGen
