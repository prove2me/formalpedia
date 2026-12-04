-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.partK_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:24:49.464124+00:00
-- url     : https://prove2.me/submissions/a7e7411f-10d2-4ad1-b83a-d7366bd8d752

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
import Theorems.hex_da.hex_55.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticePartsOverBalls_baseChange_mem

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] [Fintype G] (X : FormsL LL Ks WL W G)
omit [Fintype G]
theorem solution (h : WL →ₗ[LL] WL) (hK : ∀ x ∈ X.WK, h x ∈ X.WK) (U : Submodule LL WL) (hU : ∀ x ∈ U, h x ∈ U)
    (K' : Type) [Field K'] [Algebra Ks K'] : ∀ x ∈ partK X U K', (onK X h hK).baseChange K' x ∈ partK X U K' := by
  exact baseChange_mem (onK X h hK) ((U.restrictScalars Ks).comap X.WK.subtype) fun y hy => hU (y : WL) hy
