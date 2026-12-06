-- Prove2me | solution 1 for GlobalTheory.GeoTie.SideTie.ev_eq_evI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:53.710205+00:00
-- url     : https://prove2.me/submissions/5e431a28-7fd9-4fc3-a242-29b5f5990f9a

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyPtsOfReading
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_17.hex_37.Thm_GlobalTheory_GeoTie_PtC_exists_valC
import Theorems.hex_64.hex_bc.Thm_GlobalTheory_GeoTie_cuspOf_mem_sec
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_GeoTie_valAt_tmul
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
open Formalism.MainNotions.IntegralHeckeForms (HkIdx)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T1 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m} {T0 : CoreJ D} [Algebra T0.Q.c.F D.what₂.LL]
  {Rl : RealDat3 D A3 T0.Q.c.F} {cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
  (fw : FWTie T0 Rl.toRealDat κ v₀)
variable (T : NTh D.R D.host D.what₂ D.LL0 D.nd D.ntw D.nexp)
open GlobalTheory.GeoTie.SideTie
variable {YS fw T} {i : D.ntw.Tw} {j : Fin D.R.m} {b : Bool} (Z : SideTie YS fw T i j b)
namespace GlobalTheory.GeoTie.SideTie
theorem _root_.solution {y z} (h : Z.pt y = some z) :
    ∃ (Tc : CDVR) (io : T0.Q.c.F →+* Tc.Fr) (k : Tc.Fr →+* ℂ_[D.ntw.l i]) (_ : IsReading (embC YS (T.iC i) b) Tc io k)
      (y₀ : IntFr (T0.Q.Xo ((j : ℕ) + 1)) T0.Q.c Tc io) (u : ℂ_[D.ntw.l i]), y₀.IsAlg ∧ ‖u‖ = 1 ∧
      ∀ (a : NX.KB S i b) (x : NX.FmK S ((j : ℕ) + 1)),
        T.ev i _ b ((toK YS j b).symm (a ⊗ₜ[S.Ks] x : NX.KB S i b ⊗[S.Ks] _)) y =
          T.iC i a * (u * k (evI y₀ (cuspOf YS fw j x : T0.R ((j : ℕ) + 1)))) := by
  obtain ⟨Tc, io, k, hk, y₀, u, hy, hu, hv⟩ := z.exists_valC (wtA (κ j)) (κ j).n
  refine ⟨Tc, io, k, hk, y₀, u, hy, hu, fun a x => ?_⟩
  rw [Z.ev_some h, ← hv _ (cuspOf_mem_sec YS fw j x), ← valAt_tmul]
  exact congrArg _ ((toK YS j b).apply_symm_apply _)
end GlobalTheory.GeoTie.SideTie
