-- Prove2me | solution 1 for GlobalTheory.DivSecAtlas.exists_pt_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:59.70111+00:00
-- url     : https://prove2.me/submissions/58c79869-fdc9-4298-9f28-67315533b29e

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGeneratorsStatement
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
import Definitions.hex_7c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNorm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ce.hex_24.Thm_GlobalTheory_CxPtsDense_nonempty_and_dense
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivSecAtlas
open scoped ContDiff
namespace GlobalTheory.DivSecAtlas
theorem _root_.solution {F : Type} [Field F] {Y : Var F} (σ : F →+* ℂ) {m : ℕ} {C : Fin m → Closeds Y.X}
    (hgen : ∀ i, genericPoint Y.X ∉ C i) : ∃ z : Pts Y σ, ∀ i, under z ∉ C i := by
  obtain ⟨hne, hd⟩ := GlobalTheory.CxPtsDense.nonempty_and_dense F Y σ
  haveI := hne
  let W : Y.X.Opens := ⟨(⋃ i, (C i : Set Y.X))ᶜ, (isClosed_iUnion_of_finite fun i => (C i).isClosed).isOpen_compl⟩
  have hWne : (W : Set Y.X).Nonempty :=
    ⟨genericPoint Y.X, fun h => by obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h; exact hgen i hi⟩
  obtain ⟨z, hz⟩ := (hd W hWne).nonempty
  refine ⟨z, fun i hi => ?_⟩
  have hzW : under z ∈ (W : Set Y.X) := GlobalTheory.CxPts.mem_ptsIn.1 hz
  exact hzW (Set.mem_iUnion.2 ⟨i, hi⟩)
end GlobalTheory.DivSecAtlas
