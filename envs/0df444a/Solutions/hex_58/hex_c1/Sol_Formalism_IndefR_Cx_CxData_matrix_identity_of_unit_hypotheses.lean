-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.matrix_identity_of_unit_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:14:48.409581+00:00
-- url     : https://prove2.me/submissions/3b8ec623-7ecb-4eee-b4d2-b5d03c138437

import Mathlib
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Theorems.hex_b7.hex_07.Thm_Formalism_IndefR_Cx_CxData_zetaC_mul_embedding_Pt
import Theorems.hex_60.hex_9d.Thm_Formalism_IndefR_Cx_CxData_zetaOf_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
variable {eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH} {d : X.MIDat fc}
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hW : (fc X.zs).Df1.WF) (h2 : X.H2 cr true) (hr : X.RATmu cr true) (hJ : X.JIsoR cv)
    (hRL : X.RatLev cr cv true) (hDn : X.DnLev cv true) (hUp : X.UpLev cv true) (hC : X.CoordinatesInGoodPart cr cv true)
    (hE : X.EVTie cr cv eV) (hU : X.MIUnit2 d) (hI : X.MIid eV sEE d) : X.MatrixIdentityOffBase cr (X.zetaOf d) := by
  intro u t _ φ F
  have hk := X.zetaC_mul_embedding_Pt cr cv hW h2 hr hJ hRL hDn hUp hC hE hU hI u t φ F
  by_cases h : ∃ k : K, Bs.v0.embedding k = d.ζC u t
  · apply Bs.v0.embedding.injective
    rw [map_mul, X.zetaOf_spec u t h, hk]
  · have hP : (fc X.zs).Dc.Pt u t φ F = 0 := by
      by_contra hP
      apply h
      refine ⟨X.Bdef u φ ((X.rowMat cr true t).mulVec (((fc X.zs).Df1.Pq t).mulVec F)) /
        (fc X.zs).Dc.Pt u t φ F, ?_⟩
      rw [map_div₀, ← hk, mul_div_assoc, div_self ((map_ne_zero _).2 hP), mul_one]
    rw [hP, map_zero, mul_zero] at hk
    rw [hP, mul_zero]
    exact ((map_eq_zero _).1 hk.symm).symm
end Formalism.IndefR.Cx.CxData
