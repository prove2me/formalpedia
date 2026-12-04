-- Prove2me | solution 1 for Formalism.IndefR.FWT.chiW_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:49:32.565383+00:00
-- url     : https://prove2.me/submissions/836f232f-2022-4324-945d-ce8670009ff2

import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
  {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ)
namespace Formalism.IndefR.FWT
theorem _root_.solution {μ0 : T0} (hL : R.toLevCh.Is μ0) (t : T0) (P : Pl D.host.E) (e : AE D) (he : Formalism.L2.JoinChr.IsPlIdem D e P)
    (x : (AE D)ˣ) (hx : (x : AE D) = Formalism.L2.JoinChr.locE D e (Formalism.L2.Host.unif P : D.host.Eˣ)) :
    (((Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 x : Circle) : ℂ) =
      (((R.C.mu0 i * R.xiH t * R.C.eta⁻¹).val P : ℂˣ) : ℂ) := by
  have h1 := (hL.mu0 i).2 P e he _ x hx
  have h2 := (hL.xi t).2 P e he _ x hx
  have h3 := hL.eta.2 P e he _ x hx
  show (((R.mu0 ((i : ℕ) + 1) x * R.xi t x * (R.eta x)⁻¹ : Circle)) : ℂ) =
    ((((R.C.mu0 i).locK P (Formalism.L2.Host.unif P) * (R.xiH t).locK P (Formalism.L2.Host.unif P) *
      (R.C.eta.locK P (Formalism.L2.Host.unif P))⁻¹ : ℂˣ)) : ℂ)
  rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, h1, h2, h3, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
end Formalism.IndefR.FWT
