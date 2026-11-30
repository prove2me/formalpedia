-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.bdd_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:17.091181+00:00
-- url     : https://prove2.me/submissions/fa737668-c525-4a11-b1e9-735913b346ea

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_d9.hex_c8.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_mem_bdd
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution {S : Scheme.{0}} {β : Type} {F : Filter β} {p : β → (Sp ℂ ⟶ S)} {U : S.Opens}
    {R : Type} [CommRing R] (φ : R →+* Γ(S, U)) (hφ : ∀ r, φ r ∈ bdd F p U) {t : Γ(S, U)}
    (ht : φ.IsIntegralElem t) : t ∈ bdd F p U := by
  obtain ⟨P, hP, h0⟩ := ht
  choose C hC using fun r => mem_bdd.1 (hφ r)
  refine ⟨∑ k ∈ Finset.range P.natDegree, |C (P.coeff k)| + 1, ?_⟩
  have hall : ∀ᶠ i in F, ∀ k ∈ Finset.range P.natDegree, ∀ h : centre (p i) ∈ U,
      ‖ev U (p i) h (φ (P.coeff k))‖ ≤ C (P.coeff k) :=
    (eventually_all_finset _).2 fun k _ => hC _
  filter_upwards [hall] with i hi h
  set ψ := (ev U (p i) h).comp φ with hψ
  have hm : (P.map ψ).Monic := hP.map ψ
  have hr : (P.map ψ).IsRoot (ev U (p i) h t) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, hψ, ← Polynomial.hom_eval₂, h0, map_zero]
  have hb := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hr
  rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hP.natDegree_map] at hb
  have hnn : 0 ≤ ∑ k ∈ Finset.range P.natDegree, |C (P.coeff k)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : (Finset.range P.natDegree).sup (fun k => ‖(P.map ψ).coeff k‖₊) ≤
      (⟨∑ k ∈ Finset.range P.natDegree, |C (P.coeff k)|, hnn⟩ : NNReal) := by
    refine Finset.sup_le fun k hk => ?_
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnnorm, Polynomial.coeff_map]
    exact ((hi k hk h).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |C (P.coeff k)|) (fun _ _ => abs_nonneg _) hk)
  have := hb.le.trans (add_le_add hs le_rfl)
  exact_mod_cast this
end PositivityTheory.Xgn.TorusUniformizationCompact
