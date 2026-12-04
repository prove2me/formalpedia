-- Prove2me | solution 1 for GlobalTheory.PhaseRational.placed_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:35.152586+00:00
-- url     : https://prove2.me/submissions/4d467fae-0b21-4396-919e-f738093d21d8

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRational
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.PhaseRational
theorem _root_.solution {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
    {K' : Type} [Field K'] {σ' : K' →+* ℂ} {t : T0} {v₀ : (R.MW i (sg0 D A)).Vec} {c0' : VsV D i K' →ₛₗ[σ'] (R.cV i).W}
    {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La] {ι : La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
    {bad : ℕ} {Mb I : Ideal (𝓞 D.host.E)} {N : Submodule (𝓞 D.host.E) La} {Cl : Type} [Fintype Cl]
    {Lh : Cl → Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)} {gam : Cl → ℕ} {vol : K'}
    {B : Ideal (𝓞 D.host.E) → K'} {xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ}
    {φ : (Fin (Vc D i).rank → La ⧸ N) → K'} {thAd : (Cl → VsV D i K') → AutQ (Wc D i) → ℂ}
    {Plc : (Cl → VsV D i K') → Prop} (h : ThPinsT R i σ' t v₀ c0' ι bad Mb I N Lh gam vol B xi φ thAd Plc)
    (x : A.fam.amb.FL i t) : ∃ y, Plc y ∧ ∀ q, thAd y q = R.thF i t (jVx R i t x) v₀ q.out :=
  h.reps.elim fun _ h => h.elim fun _ h => (h.2.1 x).imp fun y hy =>
    ⟨(h.2.2.2 y).2 ⟨x, hy⟩, fun q => congrFun (h.2.2.1 _ y hy) q⟩
end GlobalTheory.PhaseRational
