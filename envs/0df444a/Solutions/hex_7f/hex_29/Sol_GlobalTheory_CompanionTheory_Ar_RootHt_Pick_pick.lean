-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.Pick.pick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:31.336838+00:00
-- url     : https://prove2.me/submissions/6729384f-a291-4c24-b82f-a9f313b02f3e

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_f7.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBound
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b4.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsIndepOfSat
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Theorems.hex_06.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_exists_indep_of_sat
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_inv_nat_reg
import Theorems.hex_30.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_exists_valAt
import Theorems.hex_e1.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_valAt_zero_factor
import Theorems.hex_da.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_lie_val_unique
import Theorems.hex_58.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_mem_lat_of_val
import Theorems.hex_82.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_inChart_of_coords
import Theorems.hex_52.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_exists_cls
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_sub_coord_mem
import Theorems.hex_55.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_cls_frame
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e4.hex_c1.Thm_UpperTheory_Reformulated_B_Ud9_exists_indep_of_sat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.Pick
namespace GlobalTheory.CompanionTheory.Ar.RootHt.Pick
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (V : Lat ξ Li) (r : ℕ) (b₀ : Fin r → Li)
    (m : ℕ) (i : Fin r) (a : K → ℤ) (e₀ : Ω),
    CharZero Ω → (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → 0 < m →
    LinearIndependent Ω b₀ → Sandwich M V b₀ m → (V.gr b₀ i).IsDegOn Set.univ y a e₀ →
    ∀ (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ X),
      CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w → ∀ (B : HermitianBundle.{0} L) (MB : LieModel G z B.carrier)
      (F : SatFlag B r), (∀ j : Fin (r + 1), IsSubFibre M (flagStep Ω b₀ j.val) z MB (F.F j)) →
      ∀ c₀ : (k : K) → J k, (∀ k, w ⟨k, c₀ k⟩ ≠ 0) →
      ∃ (f : Fin i → B.carrier) (ef : Fin i → Li) (s : B.carrier) (e : Li) (t : Ω) (u : L)
        (vf : Fin i → (epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G)) (ve : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G),
        (∀ j, f j ∈ F.F i.castSucc) ∧ LinearIndependent (𝓞 L) f ∧ s ∈ F.F i.succ ∧ s ∉ F.F i.castSucc ∧
        (∀ j, ef j ∈ flagStep Ω b₀ i) ∧ e ∈ flagStep Ω b₀ (i + 1) ∧
        (∀ j, M.ValAt _ (ef j) (vf j) ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) (f j) (vf j)) ∧
        M.ValAt _ e ve ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) s ve ∧
        IsCls b₀ i e t ∧ ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (t / gen y a e₀ c₀) u ∧ u ≠ 0 := by
  intro X Ω _ ξ K _ J _ y G _ _ _ Li _ _ M V r b₀ m i a e₀ hc hall htie hm hind hsw hdeg L _ _ w z hw B MB F hsub c₀ hc₀
  have hg : IsCptGen ξ := htie.gen
  have hsub₀ : IsSubFibre M (flagStep Ω b₀ i) z MB (F.F i.castSucc) := by simpa using hsub i.castSucc
  have hsub₁ : IsSubFibre M (flagStep Ω b₀ (i + 1)) z MB (F.F i.succ) := by simpa using hsub i.succ
  set zL := spMap (algebraMap (𝓞 L) L) ≫ z with hzL

  obtain ⟨f₀, hfT, hfi⟩ := exists_indep_of_sat _ (F.F i.castSucc) hsub₀
  have hrk : Module.finrank (𝓞 L) (F.F i.castSucc) = i := (F.rank i.castSucc).trans (by simp)
  have hrk₁ : Module.finrank (𝓞 L) (F.F i.succ) = i + 1 := (F.rank i.succ).trans (by simp)
  let f : Fin i → B.carrier := fun j => f₀ (Fin.cast hrk.symm j)
  have hfi' : LinearIndependent (𝓞 L) f := hfi.comp _ (Fin.cast_injective _)
  choose ef hef vf hv hl using fun j : Fin i => hfT (Fin.cast hrk.symm j)
  have hfF : ∀ j, f j ∈ F.F i.castSucc := fun j =>
    (hsub₀ _).2 ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span (hfT _)⟩

  obtain ⟨s, ⟨e, he, ve, hve, hsv⟩, hs0⟩ : ∃ s, (∃ e ∈ flagStep Ω b₀ (i + 1), ∃ v : epsAt zL ⟶ G,
      M.ValAt zL e v ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) s v) ∧ s ∉ F.F i.castSucc := by
    by_contra hno
    push_neg at hno
    have hle : F.F i.succ ≤ F.F i.castSucc := by
      intro x hx
      obtain ⟨c, hc₁, hcx⟩ := (hsub₁ x).1 hx
      have hsp := Submodule.span_le.2 (fun t ht => hno t ht) hcx
      exact F.sat _ c x hc₁ hsp
    have heq : F.F i.succ = F.F i.castSucc := le_antisymm hle (F.mono Fin.castSucc_lt_succ.le)
    rw [heq, hrk] at hrk₁
    omega
  have hs1 : s ∈ F.F i.succ := (hsub₁ s).2 ⟨1, one_ne_zero, by
    rw [one_smul]; exact Submodule.subset_span ⟨e, he, ve, hve, hsv⟩⟩

  have h : genPt ξ ⤳ centre zL := hall _
  obtain ⟨b, π, κ, hb, hfr, hmb, hπb, hπm, hκ0, hκ, hκi, hcl⟩ := cls_frame X Ω ξ K J y G Li M V r b₀ m i a e₀ hind hsw hdeg
    ⟨centre zL, h⟩ c₀ (inChart_of_coords hw h c₀ hc₀)
  obtain ⟨t, ht⟩ := exists_cls b₀ i he
  have hm0 := inv_nat_reg (ξ := ξ) zL h hm
  have he_lat := mem_lat_of_val M hve h
  have hAr : π i e ∈ regAt ξ ⟨centre zL, h⟩ := by
    have := mul_mem hm0.2 (hπm i e he_lat)
    rwa [inv_mul_cancel_left₀ hm0.1] at this
  have hα : (m : Ω)⁻¹ * π i e ∈ regAt ξ ⟨centre zL, h⟩ := mul_mem hm0.2 hAr
  have htg : t / gen y a e₀ c₀ = (m : Ω) * ((m : Ω)⁻¹ * π i e) * κ := by
    rw [hcl e t he ht, mul_inv_cancel_left₀ hm0.1]
  have hreg : t / gen y a e₀ c₀ ∈ regAt ξ ⟨centre zL, h⟩ := by
    rw [hcl e t he ht]; exact mul_mem hAr hκ
  obtain ⟨u, hu⟩ := exists_valAt hreg
  refine ⟨f, fun j => ef j, s, e, t, u, fun j => vf j, ve, hfF, hfi', hs1, hs0, hef, he,
    fun j => ⟨hv j, hl j⟩, hve, hsv, ht, hu, ?_⟩

  rintro rfl
  have hv0 : ValAt ξ zL ((m : Ω)⁻¹ * π i e) 0 :=
    valAt_zero_factor hg zL h hm hα hκ hκi hκ0 (htg ▸ hu)
  obtain ⟨ER, _, _, ⟨MR⟩⟩ := lieModel_exists X G L zL
  obtain ⟨ev, hev, hevs, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring X G Ω ξ Li M L zL h ER MR hg inferInstance
  let ar : regAt ξ ⟨centre zL, h⟩ := ⟨_, hα⟩
  let xb : M.lat ⟨centre zL, h⟩ := ⟨_, hmb i⟩
  let xe : M.lat ⟨centre zL, h⟩ := ⟨e, he_lat⟩
  have h1 : ev (ar • xb) = 0 := by rw [hevs ar 0 xb hv0, zero_smul]
  have h2 : ((xe - ar • xb : M.lat ⟨centre zL, h⟩) : Li) = e - π i e • b i := by
    show e - ((m : Ω)⁻¹ * π i e) • (m : Ω) • b i = _
    have hmm : ((m : Ω)⁻¹ * π i e) * (m : Ω) = π i e := by
      have := hm0.1
      field_simp
    rw [smul_smul, hmm]
  have hval : M.ValAt zL e (MR.pt (ev xe)) := (hev e _).2 ⟨he_lat, rfl⟩
  have hveq : ve = MR.pt (ev xe) := lie_val_unique M hg hve hval
  have hval' : M.ValAt zL (e - π i e • b i) ve := by
    rw [hveq]
    refine (hev _ _).2 ⟨h2 ▸ (xe - ar • xb).2, ?_⟩
    have : (⟨e - π i e • b i, h2 ▸ (xe - ar • xb).2⟩ : M.lat ⟨centre zL, h⟩) = xe - ar • xb := Subtype.ext h2.symm
    rw [this, map_sub, h1, sub_zero]
  have hmem : e - π i e • b i ∈ flagStep Ω b₀ i := by
    rw [← hb i]
    exact sub_coord_mem b π hπb i (by rw [hb]; exact he)
  exact hs0 ((hsub₀ s).2 ⟨1, one_ne_zero, by
    rw [one_smul]; exact Submodule.subset_span ⟨_, hmem, ve, hval', hsv⟩⟩)
end GlobalTheory.CompanionTheory.Ar.RootHt.Pick
