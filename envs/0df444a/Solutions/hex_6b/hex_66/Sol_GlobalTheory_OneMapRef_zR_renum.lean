-- Prove2me | solution 1 for GlobalTheory.OneMapRef.zR_renum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:18:01.477686+00:00
-- url     : https://prove2.me/submissions/b4ef5795-8879-42a7-a625-e3fdd8c9d9e5

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
import Theorems.hex_cd.hex_a7.Thm_GlobalTheory_OneMapRef_denseRange_embR
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g g' : ℕ} {X' X : Data E r}
namespace GlobalTheory.OneMapRef
theorem _root_.solution (h : SameSp X' X) {bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] X'.Λ} {idx' : Fin g' ≃ X'.Ψ × Fin r}
    {idx : Fin g ≃ X.Ψ × Fin r} (hs' : IsSympl X' bas')
    {x : Frame X'.Ψ r} (hxd : x ∈ X'.dom) (q : Fin g' ≃ Fin g)
    (hpv : ∀ v, renum q (pv X idx (castFr h.psi x) v) = pv X' idx' x v) {n : ℕ} (v : Ker.WR X' n) (k : Fin n) :
    renum q (Ker.zR X idx (castFr h.psi x) (fun τ => v ⟨τ.1, h.psi.ge τ.2⟩) k) = Ker.zR X' idx' x v k := by
  refine (denseRange_embR idx' hs' hxd n).induction_on (p := fun v : Ker.WR X' n =>
    renum q (Ker.zR X idx (castFr h.psi x) (fun τ => v ⟨τ.1, h.psi.ge τ.2⟩) k) = Ker.zR X' idx' x v k) v
    (isClosed_eq ?_ ?_) (fun y => hpv (y k))
  · have := (Ker.zRLin X idx (castFr h.psi x) (n := n)).continuous_of_finiteDimensional
    have h2 : Continuous fun (v : Ker.WR X' n) (τ : X.Ψ) => v ⟨τ.1, h.psi.ge τ.2⟩ :=
      continuous_pi fun τ => continuous_apply _
    have h3 := (continuous_apply k).comp (this.comp h2)
    exact (renum q).continuous.comp h3
  · exact (continuous_apply k).comp (Ker.zRLin X' idx' x (n := n)).continuous_of_finiteDimensional
end GlobalTheory.OneMapRef
