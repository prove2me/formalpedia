-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.aPlus_smul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:16:36.13636+00:00
-- url     : https://prove2.me/submissions/dbc35577-3646-4489-b63d-3d477797b138

import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem solution {D : D7} {S T : HSp D} (C : Ctx S T)
    (τ : D.what₂.Tau)
    (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (a : ℂ) {f : WO S T → ℂ} (hf : C.IsTh f) :
    aPlus (heisO C.ψ S T) C.θ τ J z (a • f) =
      a • aPlus (heisO C.ψ S T) C.θ τ J z f := by
  have hd (v : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
      dRho (heisO C.ψ S T) C.θ τ v (a • f) =
        a • dRho (heisO C.ψ S T) C.θ τ v f := by
    funext w
    change deriv (fun t : ℝ => heisO C.ψ S T (lineAt C.θ τ v t) (a • f) w) 0 =
      a * deriv (fun t : ℝ => heisO C.ψ S T (lineAt C.θ τ v t) f w) 0
    have hfun : (fun t : ℝ => heisO C.ψ S T (lineAt C.θ τ v t) (a • f) w) =
        (fun t : ℝ => a * heisO C.ψ S T (lineAt C.θ τ v t) f w) := by
      funext t
      simp only [heisO, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact deriv_const_mul_field a
  simp only [aPlus, crea, hd]
  funext w
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
