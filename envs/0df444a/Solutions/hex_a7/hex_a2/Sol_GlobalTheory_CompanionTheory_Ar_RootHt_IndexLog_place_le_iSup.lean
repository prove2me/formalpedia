-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.place_le_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:09.965918+00:00
-- url     : https://prove2.me/submissions/d0853fba-8d1b-42a3-b449-958d9ff10891

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
import Definitions.hex_c3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBound
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_00.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_le_one_of_isIntegral_d4e9a5bfeb9b
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 L) M] (φ : M →ₗ[𝓞 L] L) {n : ℕ} (g : Fin n → M)
    (hg : Submodule.span (𝓞 L) (Set.range g) = ⊤) (v : FinitePlace L) (x : M) :
    v (φ x) ≤ ⨆ i, v (φ (g i)) := by
  have hx : x ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
  have h0 : 0 ≤ ⨆ i, v (φ (g i)) := Real.iSup_nonneg fun i ↦ apply_nonneg v _
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact le_ciSup (f := fun i ↦ v (φ (g i))) (Set.finite_range _).bddAbove i
  | zero => simpa using h0
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le ha hb)
  | smul r a _ ha =>
    rw [map_smul, Algebra.smul_def, map_mul]
    have hr : v (algebraMap (𝓞 L) L r) ≤ 1 :=
      finitePlace_le_one_of_isIntegral v (r.isIntegral_coe)
    calc v (algebraMap (𝓞 L) L r) * v (φ a) ≤ 1 * v (φ a) :=
          mul_le_mul_of_nonneg_right hr (apply_nonneg v _)
      _ ≤ _ := by simpa using ha
end GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
