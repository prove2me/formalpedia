-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.isSquare_of_sqr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:57:58.801267+00:00
-- url     : https://prove2.me/submissions/7485fd2d-6484-4dfd-a0ac-7d26fe2cf965

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_1f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModLocalSquares
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_24.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissibleSupersetFinitePlaces
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQuadraticSqrtExtensionOfNotSquare
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsQuadraticSqrtExtensionBasicFacts
import Definitions.hex_35.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTop
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupLocalSquaresEqTop
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
import Definitions.hex_18.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemGlobalNormOfMemLocalNorms
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_30.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexUnitsLocalSquaresFiniteRealPlacesLe
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_HilbertRecip_hs_eq_one_iff
import Theorems.hex_b8.hex_06.Thm_GlobalTheory_HilbertRecip_hs_eq_neg_one_iff
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_96.hex_69.Thm_GlobalTheory_HilbertRecip_mem_locNorm_iff
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_HilbertRecip_finite_over
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_bf.hex_35.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_unit
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_HilbertRecip_sUnits_mono
import Theorems.hex_f1.hex_aa.Thm_GlobalTheory_HilbertRecip_Lone_exists_left
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_81.hex_87.Thm_GlobalTheory_QNorm_Defect_evenNorms_of_le_four
import Theorems.hex_ca.hex_89.Thm_GlobalTheory_QNorm_Defect_exists_exp
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_QNorm_exists_superset_mem_sUnits
import Theorems.hex_2e.hex_2f.Thm_GlobalTheory_QNorm_hiUnits_le_sqs_hiUnits
import Theorems.hex_fc.hex_32.Thm_GlobalTheory_QNorm_mem_normSub
import Theorems.hex_3a.hex_5a.Thm_GlobalTheory_QNorm_mem_sUnits
import Theorems.hex_5d.hex_6f.Thm_GlobalTheory_QNorm_mem_sqSub
import Theorems.hex_49.hex_20.Thm_GlobalTheory_QNorm_sUnits_sup_locNorm_ne_top
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
namespace GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
private lemma not_nm_of_valuation_eq_exp_neg_one {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ))) {B z : K}
    (hE : EvenNorms w B) (hz : w z = WithZero.exp (-1)) : ¬ Nm B z := by
  rintro ⟨x, y, rfl⟩
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hc
    push_neg at hc
    rw [hc.1, hc.2] at hz
    have h0 : w ((0 : K) ^ 2 - B * 0 ^ 2) = 0 := by simp
    rw [h0] at hz
    exact WithZero.exp_ne_zero hz.symm
  obtain ⟨n, hn⟩ := hE x y hne
  rw [hn, WithZero.exp_inj] at hz
  omega
private lemma isSquare_of_valued_sub_one_lt_four {v : HeightOneSpectrum (𝓞 F)}
    (h2 : Valued.v (2 : v.adicCompletion F) = 1) (x : v.adicCompletion F)
    (hx : Valued.v (x - 1) < Valued.v (4 : v.adicCompletion F)) : IsSquare x := by
  have h4 : Valued.v (4 : v.adicCompletion F) = 1 := by
    rw [show (4 : v.adicCompletion F) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  rw [h4] at hx
  by_cases hx1 : x - 1 = 0
  · rw [sub_eq_zero.1 hx1]
    exact ⟨1, by simp⟩
  obtain ⟨n, hn⟩ := Defect.exists_exp Valued.v hx1
  have hxv : Valued.v x = 1 := by
    have hsplit : x = (x - 1) + 1 := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])]
    exact map_one _
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxv
    exact zero_ne_one hxv
  have hle : Valued.v (x - 1) ≤ WithZero.exp (-(((2 * 0 + 1 : ℕ)) : ℤ)) := by
    rw [hn] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    rw [WithZero.exp_le_exp]
    push_cast
    omega
  have hmem : Units.mk0 x hx0 ∈
      hiUnits (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))) (2 * 0 + 1) :=
    ⟨hxv, hle⟩
  obtain ⟨y, -, hy⟩ := hiUnits_le_sqs_hiUnits F v 0 (by rw [h2]; simp) hmem
  refine ⟨(y : v.adicCompletion F), ?_⟩
  have hyx := congrArg Units.val hy
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] at hyx
  rw [← hyx, sq]
private lemma not_mem_nrm_of_uniformizer_of_nonsquare_unit {r : HeightOneSpectrum (𝓞 F)} {u π : Fˣ} (h2 : r.valuation F 2 = 1)
    (hu : r.valuation F (u : F) = 1) (hus : u ∉ sqr (.inl r))
    (hπ : r.valuation F (π : F) = WithZero.exp (-1)) : π ∉ nrm (.inl r) u := by
  set K := r.adicCompletion F
  have hval : ∀ x : F, (Valued.v (algebraMap F K x) : WithZero (Multiplicative ℤ)) =
      r.valuation F x := fun x => r.valuedAdicCompletion_eq_valuation' x
  have h2' : Valued.v (2 : K) = 1 := by
    have := hval 2
    rw [map_ofNat] at this
    rw [this, h2]
  have hK2 : (2 : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h2'
    exact zero_ne_one h2'
  have hsq : ¬ IsSquare (algebraMap F K (u : F)) := fun h => hus ((mem_sqSub (algebraMap F K) u).2 h)
  have hB1 : Valued.v (algebraMap F K (u : F)) = 1 := by rw [hval, hu]
  have h4 : Valued.v (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2', one_mul]
  have hle : Valued.v (algebraMap F K (u : F) - 1) ≤ Valued.v (4 : K) := by
    rw [h4]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [hB1, map_one, max_self]
  have hE := Defect.evenNorms_of_le_four Valued.v hK2 (isSquare_of_valued_sub_one_lt_four h2') _ hB1 hsq hle
  have hP : Valued.v (algebraMap F K (π : F)) = WithZero.exp (-1) := by rw [hval, hπ]
  intro hmem
  exact not_nm_of_valuation_eq_exp_neg_one _ hE hP ((mem_normSub (algebraMap F K) (u : F) π).1 hmem)
end GlobalTheory.HilbertRecip
namespace GlobalTheory.QuadSymbol
open GlobalTheory.HilbertRecip
end GlobalTheory.QuadSymbol
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
open GlobalTheory GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertRecip
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : admitted F S) {u : Fˣ}
    (hu : u ∈ sUnits F S) (h : ∀ p, Over S p → ¬ Lone p → u ∈ sqr p) : IsSquare (u : F) := by
  classical
  by_contra hns
  have hw : ∀ p : Place F, ∃ c : Fˣ, Over S p → u ∉ sqr p →
      c ∉ nrm p u ∧ ∀ q, q ≠ p → c ∈ nrm q u := by
    intro p
    by_cases hp : Over S p ∧ u ∉ sqr p
    · have hl : Lone p := by
        by_contra hl
        exact hp.2 (h p hp.1 hl)
      obtain ⟨c, hc1, hc2⟩ := hl.exists_left hp.2
      exact ⟨c, fun _ _ => ⟨hc1, hc2⟩⟩
    · exact ⟨1, fun h1 h2 => (hp ⟨h1, h2⟩).elim⟩
  choose c hc using hw
  obtain ⟨S₁, hSS₁, hS₁⟩ := exists_superset_mem_sUnits F ((finite_over S).toFinset.image c) S
  have hcS : ∀ p, Over S p → c p ∈ sUnits F S₁ := fun p hp =>
    hS₁ S₁ (Finset.Subset.refl S₁) (c p)
      (Finset.mem_image.2 ⟨p, (finite_over S).mem_toFinset.2 hp, rfl⟩)
  have hA₁ : admitted F S₁ := hS.mono hSS₁
  have huS₁ : u ∈ sUnits F S₁ := sUnits_mono hSS₁ hu
  have hUG : ∀ y ∈ sUnits F S₁, y ∈ sUnits F S₁ ⊔ locNorm F (u : F) S₁ :=
    fun y hy => Subgroup.mem_sup_left hy
  have hpm : ∀ q (x : Fˣ), hs q x u ≠ -1 → hs q x u = 1 := fun q x hx =>
    (Int.units_eq_one_or _).resolve_right hx
  have L2 : ∀ (X : Finset (Place F)) (x : Fˣ),
      (∀ q, Over S₁ q → hs q x u = -1 → Over S q ∧ q ∈ X) →
        x ∈ sUnits F S₁ ⊔ locNorm F (u : F) S₁ := by
    intro X
    refine Finset.induction_on X ?_ ?_
    · intro x hx
      apply Subgroup.mem_sup_right
      rw [mem_locNorm_iff]
      intro q hq
      rw [← hs_eq_one_iff]
      exact hpm q x (fun h' => by simpa using (hx q hq h').2)
    · intro p X _ ih x hx
      by_cases hb : Over S₁ p ∧ hs p x u = -1
      · obtain ⟨hpS, -⟩ := hx p hb.1 hb.2
        have hus : u ∉ sqr p := fun hsq => by
          have h1 := hs_eq_one_iff.2 (mem_nrm_of_sqr hsq x)
          rw [hb.2] at h1
          exact absurd h1 (by decide)
        obtain ⟨hc1, hc2⟩ := hc p hpS hus
        have hxc : x * c p ∈ sUnits F S₁ ⊔ locNorm F (u : F) S₁ := by
          apply ih
          intro q hq hq'
          rw [hs_mul_left] at hq'
          by_cases hqp : q = p
          · rw [hqp, hb.2, hs_eq_neg_one_iff.2 hc1] at hq'
            exact absurd hq' (by decide)
          · rw [hs_eq_one_iff.2 (hc2 q hqp), mul_one] at hq'
            obtain ⟨h1, h2⟩ := hx q hq hq'
            exact ⟨h1, (Finset.mem_insert.1 h2).resolve_left hqp⟩
        have he : x = x * c p * (c p)⁻¹ := by group
        rw [he]
        exact mul_mem hxc (inv_mem (hUG _ (hcS p hpS)))
      · apply ih
        intro q hq hq'
        obtain ⟨h1, h2⟩ := hx q hq hq'
        refine ⟨h1, (Finset.mem_insert.1 h2).resolve_left ?_⟩
        rintro rfl
        exact hb ⟨hq, hq'⟩
  have L1 : ∀ (X : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ),
      (∀ q, Over S₁ q → hs q x u = -1 → Over S q ∨ ∃ r ∈ X, q = .inl r) →
        x ∈ sUnits F S₁ ⊔ locNorm F (u : F) S₁ := by
    intro X
    refine Finset.induction_on X ?_ ?_
    · intro x hx
      apply L2 (finite_over S).toFinset x
      intro q hq hq'
      rcases hx q hq hq' with h1 | ⟨r, hr, -⟩
      · exact ⟨h1, (finite_over S).mem_toFinset.2 h1⟩
      · simp at hr
    · intro r X _ ih x hx
      by_cases hb : r ∈ S₁ ∧ r ∉ S ∧ hs (.inl r) x u = -1
      · obtain ⟨hr1, hr2, hr3⟩ := hb
        obtain ⟨h2, π, hπ, hπ'⟩ := hS r hr2
        have hπ0 : π ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hπ
          exact WithZero.exp_ne_zero hπ.symm
        obtain ⟨πu, hπu⟩ : ∃ πu : Fˣ, (πu : F) = π := ⟨Units.mk0 π hπ0, rfl⟩
        subst hπu
        have hus : u ∉ sqr (.inl r) := fun hsq => by
          have h1 := hs_eq_one_iff.2 (mem_nrm_of_sqr hsq x)
          rw [hr3] at h1
          exact absurd h1 (by decide)
        have hur : r.valuation F (u : F) = 1 := (mem_sUnits F S u).1 hu r hr2
        have hπr : hs (.inl r) πu u = -1 :=
          hs_eq_neg_one_iff.2 (not_mem_nrm_of_uniformizer_of_nonsquare_unit h2 hur hus hπ)
        have hπw : ∀ w, w ∉ S → w ≠ r → hs (.inl w) πu u = 1 := by
          intro w hw hwr
          apply hs_eq_one_iff.2
          exact mem_nrm_of_unit (hS w hw).1 (hπ' w hw hwr) ((mem_sUnits F S u).1 hu w hw)
        have hπS : πu ∈ sUnits F S₁ := by
          rw [mem_sUnits]
          intro w hw
          exact hπ' w (fun h' => hw (hSS₁ h')) (fun h' => hw (h' ▸ hr1))
        have hxπ : x * πu ∈ sUnits F S₁ ⊔ locNorm F (u : F) S₁ := by
          apply ih
          intro q hq hq'
          rw [hs_mul_left] at hq'
          rcases q with w | σ
          · by_cases hwS : w ∈ S
            · exact Or.inl hwS
            · by_cases hwr : w = r
              · rw [hwr, hr3, hπr] at hq'
                exact absurd hq' (by decide)
              · rw [hπw w hwS hwr, mul_one] at hq'
                rcases hx (.inl w) hq hq' with h1 | ⟨r', hr', hq''⟩
                · exact Or.inl h1
                · refine Or.inr ⟨r', ?_, hq''⟩
                  rcases Finset.mem_insert.1 hr' with h3 | h3
                  · exact (hwr ((Sum.inl.inj hq'').trans h3)).elim
                  · exact h3
          · exact Or.inl trivial
        have he : x = x * πu * πu⁻¹ := by group
        rw [he]
        exact mul_mem hxπ (inv_mem (hUG _ hπS))
      · apply ih
        intro q hq hq'
        rcases hx q hq hq' with h1 | ⟨r', hr', hq''⟩
        · exact Or.inl h1
        · rcases Finset.mem_insert.1 hr' with h3 | h3
          · rw [hq'', h3] at hq hq'
            by_cases hrS : r ∈ S
            · exact Or.inl (hq'' ▸ h3 ▸ hrS)
            · exact (hb ⟨hq, hrS, hq'⟩).elim
          · exact Or.inr ⟨r', h3, hq''⟩
  apply sUnits_sup_locNorm_ne_top F u S₁ hA₁ huS₁ hns
  rw [eq_top_iff]
  intro x _
  apply L1 S₁ x
  intro q hq _
  rcases q with w | σ
  · exact Or.inr ⟨w, hq, rfl⟩
  · exact Or.inl trivial
end GlobalTheory.HilbertRecip
