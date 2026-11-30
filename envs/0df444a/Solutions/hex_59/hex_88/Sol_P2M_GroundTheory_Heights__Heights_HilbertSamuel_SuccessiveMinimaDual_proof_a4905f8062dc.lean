-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_proof_a4905f8062dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:44.074621+00:00
-- url     : https://prove2.me/submissions/ddfacee6-5a55-4524-85db-c44c9c3449d3

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_76.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EventuallyBlocksNeZero
import Theorems.hex_1c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_blocks_ne_zero_55b7036da7bb
import Theorems.hex_f9.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_congr_add_const_c66f6fdf57e1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SuccessiveMinimaDual
theorem _root_.solution (hG1 : G1.Statement) (hW : EmbeddingWeight.Statement)
    (hT : TwistIntersection.Statement) : SuccessiveMinimaDual.Statement := by
  intro K _ ι _ Ω _ F _ _ _ y D a A P0 II Λ hD hII hvar hbir ha hP0 hsemi hconj hΛ hΛc huniq hmon
  obtain ⟨B, hBa, hBs, hBc, hBloc⟩ := hW K ι Ω F y Λ hΛ hΛc huniq
  have hA' : (A.tensor B).a = fun k => (a k : ℤ) := by
    rw [show (A.tensor B).a = A.a + B.a from rfl, ha, hBa, add_zero]
  have hsemi' : IsSemipositiveRel P0 (mCoordIdeal y) (A.tensor B) := by
    refine ⟨hsemi.1.mul hBs, fun z hz w hw => ?_⟩
    obtain ⟨sg, hsg, -⟩ := huniq z hz
    have hev : (fun x => Real.log ((A.tensor B).h x)) =ᶠ[𝓝 z]
        fun x => Real.log (A.h x) + Real.log (Λ sg) := by
      filter_upwards [hBloc z hz sg hsg, eventually_blocks_ne_zero hz.1] with x h1 h2
      rw [show (A.tensor B).h x = A.h x * B.h x from rfl, h1,
        Real.log_mul (A.pos x h2).ne' (hΛ sg).ne']
    rw [leviForm_congr_add_const _ hev]
    exact hsemi.2 z hz w hw
  have hconj' : IsConjInvariantH (A.tensor B) := fun z => by
    show A.h _ * B.h _ = A.h z * B.h z
    rw [hconj z, hBc z]
  have hmon' : MonomialsBounded (mCoordIdeal y) (A.tensor B) a := by
    intro z hz μ hμ
    obtain ⟨sg, hsg, -⟩ := huniq z hz
    have hb := hmon z hz sg hsg μ hμ
    have hBz : B.h z = Λ sg := (hBloc z hz sg hsg).eq_of_nhds
    show _ ≤ A.h z * B.h z
    rw [hBz, mul_comm]
    exact hb
  have h0 := hG1 K ι Ω y D a (A.tensor B) P0 II hD hII hvar hbir hA' hP0 hsemi' hmon' hconj'
  rwa [hT K ι Ω F y D a A B II Λ hD hII hvar hbir ha hsemi.1 hBa hBs hΛ huniq hBloc] at h0
end SuccessiveMinimaDual
end GroundTheory.Heights₂.Heights.HilbertSamuel
