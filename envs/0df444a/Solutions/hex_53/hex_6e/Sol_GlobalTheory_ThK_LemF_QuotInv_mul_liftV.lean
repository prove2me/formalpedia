-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.mul_liftV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:13.06343+00:00
-- url     : https://prove2.me/submissions/68f7e4f2-8914-46e6-b6d6-7510329c09fb

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdele
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LatVac_at_liftV
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF.QuotInv
theorem _root_.solution (v : Pl F) (u : AF F) (a : Fv F v) :
    u * GlobalTheory.LatVac.liftV v a = GlobalTheory.LatVac.liftV v (evFin F v u * a) := by
  have h1 : At (evFin F v) (u * GlobalTheory.LatVac.liftV v a - GlobalTheory.LatVac.liftV v (evFin F v u * a)) := fun w hw => by
    have a1 := GlobalTheory.LatVac.at_liftV v a w hw
    have a2 := GlobalTheory.LatVac.at_liftV v (evFin F v u * a) w hw
    rw [smul_eq_mul] at a1 a2 ⊢
    rw [mul_sub, mul_left_comm, a1, a2, mul_zero, sub_zero]
  have h2 := partFin_of_at h1
  rw [partFin, smul_eq_mul, mul_comm] at h2
  have h3 := GlobalTheory.LatVac.at_liftV v (1 : Fv F v) (u * GlobalTheory.LatVac.liftV v a - GlobalTheory.LatVac.liftV v (evFin F v u * a))
    (by rw [map_sub, map_mul, GlobalTheory.LatVac.evFin_liftV, GlobalTheory.LatVac.evFin_liftV, sub_self])
  rw [smul_eq_mul, h2] at h3
  exact sub_eq_zero.1 h3
end GlobalTheory.ThK.LemF.QuotInv
