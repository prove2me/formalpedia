-- Prove2me | solution 1 for GlobalTheory.HWL.Back.exists_layers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:04.734294+00:00
-- url     : https://prove2.me/submissions/fc5f7393-d37d-46b2-95a5-5eee40b55521

import Mathlib
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LayersOfExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Back
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {W : LocWach PD LL O v n} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
namespace GlobalTheory.HWL.Back
theorem _root_.solution [FiniteDimensional Qp LL] (hO : Function.Injective (algebraMap O LL))
    (C : CmpTie W E ιdR p1 tS zS) {zl : PowerSeries Zl →+* LetA O n}
    (hproj : ∀ T, @Module.Projective (PowerSeries Zl) _ ↥(W.N T) _ (Module.compHom _ zl))
    (hz : ∀ (ι : LL →ₐ[Qp] BdR) (ζ : LL), ι ζ = zS → ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j))
    {s : ℕ} (hs : W.s = s) :
    ∃ (Γ : WGam PD LL O v n s) (R : WSer Γ) (I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA) (E' : WEt I)
      (Mo : WN E' zl), Γ.emb = W.emb ∧ I.io = E.io ∧ Nonempty (WCl E') ∧
        Nonempty (WCmp Mo ιdR p1 tS zS) := by
  subst hs
  exact ⟨gam W, ser C, io hO C, et hO C, wn hO C hproj, rfl, rfl, ⟨cl hO C⟩, ⟨cm hO C hproj hz⟩⟩
end GlobalTheory.HWL.Back
