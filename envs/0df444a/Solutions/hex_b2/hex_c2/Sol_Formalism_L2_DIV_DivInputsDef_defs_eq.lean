-- Prove2me | solution 1 for Formalism.L2.DIV.DivInputsDef.defs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:19:58.301182+00:00
-- url     : https://prove2.me/submissions/2e95e7ae-98f6-48dd-b9ca-04d15f99dd3a

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable [IsTotallyComplex K] {A : FamIn K G Pl0 T m} {s : ℕ} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G}
  {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)}
  {Zsc : DefSub A.fam.amb → IndefScale A.fam.base} {C CH : ℝ} {Pk : IndefPkg A.fam.amb (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) C CH}
  {Pl : Type} [Fintype Pl] [DecidableEq Pl] {R : RecNums A.fam.base.J Pl} {u : (Dc Pk.Zs).Mem}
  {Nu : Submodule (𝓞 K) (Fin ((Dc Pk.Zs).a u) → K)} {sg : HeightOneSpectrum (𝓞 K) → ℝ}
namespace Formalism.L2.DIV
namespace DivInputsDef
theorem _root_.solution (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep)
    (I : DivInputsDef A s P0 ψ0 P1 ψ1 Dc Sp Zsc C CH Pk R u Nu sg) :
    (I.toDivInputs0 hOk hsep).Sy = SyOf (A.side P0 ψ0 Pk.Zs) Pk.core.base.toIndefData ∧
      (I.toDivInputs0 hOk hsep).gy = (fun y => (vw y ((Fintype.card G * s : ℕ) : K) : ℝ)) ∧
      (I.toDivInputs0 hOk hsep).LG = R.lam0 + Real.log (s : ℝ) ∧
      (I.toDivInputs0 hOk hsep).ηy = etaYOf A P0 ψ0 Pk.Zs s Pk.core.base.μ Pk.core.base.D ∧
      (I.toDivInputs0 hOk hsep).E2 = (fun j => I.bd j + Real.log (I.dg : ℝ) + Real.log (s : ℝ)) ∧
      (I.toDivInputs0 hOk hsep).E3 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end DivInputsDef
end Formalism.L2.DIV
