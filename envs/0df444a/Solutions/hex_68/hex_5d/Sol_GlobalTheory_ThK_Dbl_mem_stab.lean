-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:38:43.115485+00:00
-- url     : https://prove2.me/submissions/ab0942be-570b-44b0-8745-46e9dbc7770c

import Definitions.hex_88.hex_20.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Unfold0
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSetIntegralFundamentalDomainEqZeroByOrbits
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
end GlobalTheory.ThK.Dbl
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
theorem solution (he : ∀ h h', IsEmb h h' (e (h, h'))) (q : Cos σ Y) (x : UA σ Y.J) :
    x ∈ (@MulAction.stabilizer _ _ _ (cosAct he) q).map (ratU σ Y.J).subtype ↔
      x ∈ ratU σ Y.J ∧ q.out.1 * e (1, x) * q.out.1⁻¹ ∈ par2 σ Y := by
  have k : ∀ δ : ratU σ Y.J, δ ∈ @MulAction.stabilizer _ _ _ (cosAct he) q ↔ q.out.1 * e (1, δ) * q.out.1⁻¹ ∈ par2 σ Y := fun δ => by
    change rmul (ratE he δ⁻¹) q = q ↔ _
    conv_lhs => rw [← q.out_eq]
    refine (cos_eq (a := q.out * ratE he δ⁻¹)).trans ?_
    change q.out.1 * (q.out.1 * e (1, δ.1⁻¹))⁻¹ ∈ par2 σ Y ↔ _
    rw [mul_inv_rev, ← map_inv, Prod.inv_mk, inv_one, inv_inv, mul_assoc]
  exact ⟨fun ⟨δ, h, e⟩ => e ▸ ⟨δ.2, (k δ).1 h⟩, fun h => ⟨⟨x, h.1⟩, (k _).2 h.2, rfl⟩⟩
