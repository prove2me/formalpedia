-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.PinB.akCount_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:23:58.724609+00:00
-- url     : https://prove2.me/submissions/47c3b1b9-c74a-4aa7-8f63-6ea31b465ff0

import Definitions.hex_53.hex_a5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFEqLocFAdjoinCut
import Definitions.hex_9b.hex_06.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_EqBlockOfFix
import Definitions.hex_d6.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsExactLift
import Definitions.hex_7a.hex_73.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RedEqOfSubMem
import Definitions.hex_59.hex_15.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFSpanConsBasis
import Theorems.hex_27.hex_d3.Thm_Formalism_HermitianLattices_Ext_L3_PinB_prodEquiv_apply
import Theorems.hex_77.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_PinB_consBasis_inl
import Theorems.hex_8d.hex_02.Thm_Formalism_HermitianLattices_Ext_L3_PinB_consBasis_inr
import Theorems.hex_0b.hex_5b.Thm_Formalism_HermitianLattices_Ext_L3_PinB_locF_span_consBasis
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_e5.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_LocalSpans_exists_basis_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_5c.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_NormResidues_finite_quot
import Theorems.hex_38.hex_42.Thm_Formalism_HermitianLattices_Ext_L3_PinC_exists_aut_map
import Theorems.hex_7a.hex_1c.Thm_Formalism_HermitianLattices_Ext_L3_PinC_locF_eq_locF_adjoin_cut
import Theorems.hex_d8.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_PinE_card_split
import Theorems.hex_af.hex_e2.Thm_Formalism_HermitianLattices_Ext_L3_PinF_exists_exact_lift
import Theorems.hex_16.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_PinG_exists_matrix
import Theorems.hex_73.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_PinG_red_bM
import Theorems.hex_07.hex_b2.Thm_Formalism_HermitianLattices_Ext_L3_PinG_red_eq_of_sub_mem
import Theorems.hex_05.hex_cd.Thm_Formalism_HermitianLattices_Ext_L3_PinG_red_form
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_97.hex_bd.Thm_Formalism_HermitianLattices_Ext_L3_UnitaryNormCounts_card_split
import Theorems.hex_c8.hex_2c.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_finite_quot
import Theorems.hex_fc.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_integralBasisSpans_akCount_eq
import Theorems.hex_e1.hex_df.Thm_Formalism_HermitianLattices_Ext_L3_integralBasisSpans_congrP_int
import Theorems.hex_32.hex_43.Thm_Formalism_HermitianLattices_Ext_L3_integralBasisSpans_nkCount_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Matrix
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.PinB
open idealPowerSpanBounds integralBasisSpans
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.PinB
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') (h1 : h S.x₀ S.x₀ = 1) {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) (hx : S.x₀ ∈ L)
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) (hv : vd h L 𝔭 ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    akCount h L 𝔭 k = nkCount h L 𝔭 k 1 * akCount h' (S.cut L) 𝔭 k := by
  classical
  haveI : 𝔭.IsPrime := h𝔭.isPrime
  haveI : Fact (IsFixF K F) := ⟨hF⟩

  obtain ⟨π, hπ⟩ : ∃ π : V →ₗ[K] V', ∀ v, π v = ((prodEquiv S).symm v).2 :=
    ⟨(LinearMap.snd K K V') ∘ₗ (prodEquiv S).symm.toLinearMap, fun v => rfl⟩
  have hdec : ∀ v : V, v = h S.x₀ v • S.x₀ + S.ι (π v) := by
    intro v
    obtain ⟨c, a, hv⟩ : ∃ c a, (prodEquiv S).symm v = (c, a) := ⟨_, _, rfl⟩
    have hv' : v = c • S.x₀ + S.ι a := by
      rw [← prodEquiv_apply, ← hv, LinearEquiv.apply_symm_apply]
    have hc : h S.x₀ v = c := by
      rw [hv', map_add, map_smul, h1, S.orth]
      simp
    have ha : π v = a := by rw [hπ, hv]
    rw [hc, ha]
    exact hv'
  have hπι : ∀ a, π (S.ι a) = a := by
    intro a
    have e := hdec (S.ι a)
    rw [S.orth, zero_smul, zero_add] at e
    exact (S.inj e).symm
  have hcutEq : S.cut L = L.map (π.restrictScalars (𝓞 K)) := by
    ext a
    constructor
    · intro ha
      exact ⟨S.ι a, ha, hπι a⟩
    · rintro ⟨v, hv, rfl⟩
      show S.ι (π v) ∈ L
      obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hLi _ hx _ hv)
      have e : S.ι (π v) = v - h S.x₀ v • S.x₀ := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact (hdec v).symm
      rw [e, ← hc, algebraMap_smul]
      exact L.sub_mem hv (L.smul_mem c hx)
  have hcutL : Submodule.IsLattice K (S.cut L) := by
    rw [hcutEq]
    refine ⟨hL.fg.map _, ?_⟩
    rw [Submodule.map_coe]
    change Submodule.span K (π '' (L : Set V)) = ⊤
    rw [Submodule.span_image, hL.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact fun a => ⟨S.ι a, hπι a⟩

  obtain ⟨b', hb'L, hb'⟩ := Formalism.HermitianLattices.Ext.L3.LocalSpans.exists_basis_locF hcutL h𝔭
  have hm : ∀ i, S.ι (b' i) ∈ L := hb'L
  have hH'ex : ∀ i j, ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = h' (b' i) (b' j) := by
    intro i j
    have e := hLi _ (hm i) _ (hm j)
    rw [S.isom] at e
    exact Submodule.mem_one.1 e
  obtain ⟨H', hH'⟩ : ∃ H' : Matrix (Fin (finrank K V')) (Fin (finrank K V')) (𝓞 K),
      ∀ i j, algebraMap (𝓞 K) K (H' i j) = h' (b' i) (b' j) :=
    ⟨Matrix.of fun i j => (hH'ex i j).choose, fun i j => (hH'ex i j).choose_spec⟩
  set bb := consBasis S b' with hbbdef
  have hbb : locF 𝔭 (spanO bb) = locF 𝔭 L :=
    (locF_span_consBasis S b' hb'L h𝔭 hb').trans
      (Formalism.HermitianLattices.Ext.L3.PinC.locF_eq_locF_adjoin_cut hK hF S h1 hLi h𝔭
        (Formalism.HermitianLattices.Ext.L3.LocF.le_locF 𝔭 L hx)).symm
  have hbbL : ∀ p, bb p ∈ L := by
    rintro (u | i)
    · rw [hbbdef, consBasis_inl]; exact hx
    · rw [hbbdef, consBasis_inr]; exact hm i
  have hHH : ∀ p q, algebraMap (𝓞 K) K (Formalism.HermitianLattices.Ext.L3.PinE.HH H' p q) = h (bb p) (bb q) := by
    rintro (u | i) (u' | j)
    · rw [hbbdef]
      simp only [consBasis_inl]
      rw [h1]
      simp [Formalism.HermitianLattices.Ext.L3.PinE.HH]
    · rw [hbbdef]
      simp only [consBasis_inl, consBasis_inr]
      rw [S.orth]
      simp [Formalism.HermitianLattices.Ext.L3.PinE.HH]
    · rw [hbbdef]
      simp only [consBasis_inl, consBasis_inr]
      have e : starRingEnd K (h S.x₀ (S.ι (b' i))) = h (S.ι (b' i)) S.x₀ := by
        first
          | exact hs S.x₀ (S.ι (b' i))
          | exact hs.eq S.x₀ (S.ι (b' i))
      rw [← e, S.orth]
      simp [Formalism.HermitianLattices.Ext.L3.PinE.HH]
    · rw [hbbdef]
      simp only [consBasis_inr]
      rw [S.isom]
      simp [Formalism.HermitianLattices.Ext.L3.PinE.HH, hH']
  have hmapHH : (Formalism.HermitianLattices.Ext.L3.PinE.HH H').map (Ideal.Quotient.mk (extP K 𝔭 ^ k)) =
      Formalism.HermitianLattices.Ext.L3.PinE.HH (H'.map (Ideal.Quotient.mk (extP K 𝔭 ^ k))) := by
    ext p q
    rcases p with u | i <;> rcases q with u' | j <;>
      simp [Formalism.HermitianLattices.Ext.L3.PinE.HH, Matrix.one_apply]

  have htr : ∀ x : Unit ⊕ Fin (finrank K V') → 𝓞 K ⧸ extP K 𝔭 ^ k,
      star x ⬝ᵥ (Formalism.HermitianLattices.Ext.L3.PinE.HH (H'.map (Ideal.Quotient.mk (extP K 𝔭 ^ k))) *ᵥ x) = 1 →
      ∃ G G' : Matrix (Unit ⊕ Fin (finrank K V')) (Unit ⊕ Fin (finrank K V')) (𝓞 K ⧸ extP K 𝔭 ^ k),
        Gᴴ * Formalism.HermitianLattices.Ext.L3.PinE.HH (H'.map (Ideal.Quotient.mk (extP K 𝔭 ^ k))) * G =
          Formalism.HermitianLattices.Ext.L3.PinE.HH (H'.map (Ideal.Quotient.mk (extP K 𝔭 ^ k))) ∧
        G * G' = 1 ∧ G *ᵥ Formalism.HermitianLattices.Ext.L3.PinE.e₀ = x := by
    intro x hx1
    obtain ⟨c, hc⟩ : ∃ c : Unit ⊕ Fin (finrank K V') → 𝓞 K,
        ∀ p, Ideal.Quotient.mk (extP K 𝔭 ^ k) (c p) = x p :=
      ⟨fun p => (Ideal.Quotient.mk_surjective (x p)).choose,
        fun p => (Ideal.Quotient.mk_surjective (x p)).choose_spec⟩
    set w : ↥(locF 𝔭 (spanO bb)) := ∑ p, c p • Formalism.HermitianLattices.Ext.L3.PinG.bM bb 𝔭 p with hwdef
    have hred : Formalism.HermitianLattices.Ext.L3.PinG.red bb h𝔭 k w = x := by
      funext q
      simp [hwdef, map_sum, map_smul, Formalism.HermitianLattices.Ext.L3.PinG.red_bM, Pi.single_apply, hc,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      rcases q with ⟨⟩ | i <;> simp
    have hwL : (w : V) ∈ L := by
      rw [hwdef, Submodule.coe_sum]
      exact Submodule.sum_mem _ (fun p _ => by
        rw [Submodule.coe_smul]
        exact Submodule.smul_mem _ _ (hbbL p))
    obtain ⟨z, hz⟩ := Submodule.mem_one.1 (hLi _ hwL _ hwL)
    have hform := Formalism.HermitianLattices.Ext.L3.PinG.red_form h bb hHH h𝔭 k w w hz.symm
    rw [hred, hmapHH, hx1] at hform
    have hcong : CongrP 𝔭 k (h (w : V) (w : V)) 1 := by
      have e := (Formalism.HermitianLattices.Ext.L3.integralBasisSpans.congrP_int h𝔭 k z 1).2 (by rw [map_one]; exact hform.symm)
      rwa [map_one, hz] at e
    obtain ⟨z', hz'L, hz'1, hz'd⟩ :=
      Formalism.HermitianLattices.Ext.L3.PinF.exists_exact_lift hK hF hs hd hL hLi h𝔭 h1 hk hwL hcong
    obtain ⟨g, hg, hgx⟩ :=
      Formalism.HermitianLattices.Ext.L3.PinC.exists_aut_map hK hF hs hd S h1 hL hLi hx h𝔭 hv hz'L hz'1
    rw [← hbb] at hg
    obtain ⟨G, G', hGf, hGG, hGred⟩ := Formalism.HermitianLattices.Ext.L3.PinG.exists_matrix h bb hHH h𝔭 k hg
    refine ⟨G, G', by rw [← hmapHH]; exact hGf, hGG, ?_⟩
    have hz'm : z' ∈ locF 𝔭 (spanO bb) := by rw [hbb]; exact hz'L
    have e1 := hGred (Formalism.HermitianLattices.Ext.L3.PinG.bM bb 𝔭 (Sum.inl ())) ⟨z', hz'm⟩ (by
      show z' = g (bb (Sum.inl ()))
      rw [hbbdef, consBasis_inl, hgx])
    rw [Formalism.HermitianLattices.Ext.L3.PinG.red_bM] at e1
    have e2 : Formalism.HermitianLattices.Ext.L3.PinG.red bb h𝔭 k ⟨z', hz'm⟩ = Formalism.HermitianLattices.Ext.L3.PinG.red bb h𝔭 k w :=
      Formalism.HermitianLattices.Ext.L3.PinG.red_eq_of_sub_mem bb h𝔭 k _ _ (by
        have e := hz'd
        rw [← hbb] at e
        exact e)
    rw [← hred, ← e2, e1]
    rfl
  haveI : Finite (𝓞 K ⧸ extP K 𝔭 ^ k) := Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds.finite_quot (K := K) h𝔭 k
  rw [Formalism.HermitianLattices.Ext.L3.integralBasisSpans.akCount_eq h h𝔭 bb hbb hHH k, hmapHH,
    Formalism.HermitianLattices.Ext.L3.PinE.card_split _ htr,
    Formalism.HermitianLattices.Ext.L3.integralBasisSpans.nkCount_eq h h𝔭 bb hbb hHH k 1, hmapHH,
    Formalism.HermitianLattices.Ext.L3.integralBasisSpans.akCount_eq h' h𝔭 b' hb' hH' k]
  simp
end Formalism.HermitianLattices.Ext.L3.PinB
