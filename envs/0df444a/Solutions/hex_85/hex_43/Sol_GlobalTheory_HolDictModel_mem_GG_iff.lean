-- Prove2me | solution 1 for GlobalTheory.HolDictModel.mem_GG_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:41.588303+00:00
-- url     : https://prove2.me/submissions/04882c7b-e9f7-4931-8073-105af1ab10f3

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolomorphicSectionSignatureOneOne
import Theorems.hex_ff.hex_e4.Thm_GlobalTheory_HolDictModel_gram_model
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDictModel
open GlobalTheory.HolDict
variable {D : D7}
namespace GlobalTheory.HolDictModel
theorem _root_.solution (V : HSp D) (X : ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E V.rank) (hX : ModelW V rfl X) (τ : X.Ψ) (ρ : D.what₂.Tau)
    (hτ : τ.1 = tauE D ρ) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ V.rank) :
    ReciprocityTheory.ChartRestriction.G.FD.mat x τ ∈ frDom (gramAt D V ρ) X.p0 ↔ (ReciprocityTheory.ChartRestriction.G.FD.mat x τ).det ≠ 0 ∧
      ∀ i : Fin (V.rank + 1), 0 < ReciprocityTheory.ChartRestriction.G.FD.psgn X.p0 i * (ReciprocityTheory.ChartRestriction.G.FD.dmin X.Gm x τ i).re := by
  have hG : X.Gm = -V.gramᵀ := hX.1
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [ReciprocityTheory.ChartRestriction.G.FD.dmin, hG, hτ, gram_model, ReciprocityTheory.ChartRestriction.G.FD.lminor, ReciprocityTheory.ChartRestriction.G.FD.lminor, ← transpose_submatrix,
    det_transpose]
end GlobalTheory.HolDictModel
