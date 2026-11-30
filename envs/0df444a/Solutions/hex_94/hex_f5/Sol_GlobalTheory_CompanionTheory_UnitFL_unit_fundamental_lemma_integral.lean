-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:17:05.079602+00:00
-- url     : https://prove2.me/submissions/5239543d-d92e-4b1a-bbca-0fd913b1bebd

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_4a.hex_64.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_doubleCoset_reps
import Theorems.hex_4a.hex_36.Thm_GlobalTheory_CompanionTheory_UnitFL_tsum_match
import Theorems.hex_21.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206
import Theorems.hex_18.hex_d2.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_matching_reps
import Theorems.hex_51.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_incl__13f298c7ba66
import Theorems.hex_93.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca
import Theorems.hex_4f.hex_13.Thm_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_pow_finrank
import Theorems.hex_11.hex_17.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_twConj_eq
import Theorems.hex_d2.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17
import Theorems.hex_3d.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_mem__6cc3a09cef84
import Theorems.hex_f7.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
import Theorems.hex_30.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6
import Theorems.hex_ad.hex_8c.Thm_GlobalTheory_CompanionTheory_UnitFL_measurable_unitFn_comp
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_CompanionTheory_UnitFL_centralizer_comm
import Theorems.hex_6b.hex_2b.Thm_GlobalTheory_CompanionTheory_UnitFL_t2Space_general_linear_group
import Theorems.hex_9e.hex_86.Thm_PositivityTheory_Rg_Tf_Loc_conj_twCent_mem_centralizer
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution (hD : D0a) (hT : T0) (hA1 : A1) (hA2 : A2) (hA3 : A3) (hN4 : N4) (hL3 : L3)
    (hL4 : L4) (hH2 : H2) (hH3 : H3) (hH4 : H4) (hun : IsUnramifiedLoc k E) (σ : E ≃ₐ[k] E)
    (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)]
    [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
    (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k))
    (hμE : μE.IsHaarMeasure) (hμk : μk.IsHaarMeasure)
    (hE1 : μE (unitGL (n := Fin n) E : Set (GL (Fin n) E)) = 1)
    (hk1 : μk (unitGL (n := Fin n) k : Set (GL (Fin n) k)) = 1)
    (δ : GL (Fin n) E) (γ : GL (Fin n) k) (h : GL (Fin n) E)
    (μδ : Measure (twCent (sigmaGL σ) δ)) (μγ : Measure (Subgroup.centralizer {γ}))
    (hreg : IsTwRegSemisimple σ δ) (hN : normGL σ δ = h * incl γ * h⁻¹)
    (hμδ : μδ.IsHaarMeasure) (hμγ : μγ.IsHaarMeasure)
    (hcomp : Measure.map (fun x : twCent (sigmaGL σ) δ => h⁻¹ * (x : GL (Fin n) E) * h) μδ =
      Measure.map (fun t : Subgroup.centralizer {γ} => incl (t : GL (Fin n) k)) μγ)
    (hγ : IsUnitIntegral γ) :
    twOrbIntegral (sigmaGL σ) μE δ μδ (unitFn E) = orbIntegral μk γ μγ (unitFn k) := by
  obtain ⟨-, -, hincl, hσK, -, -⟩ := hD k E hun σ hgen
  have hsepE : ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable := by
    have h0 : ((normGL σ δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable := hreg
    rw [hN, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj] at h0
    exact h0
  have hγreg : IsRegSemisimple γ := by
    rw [charpoly_incl'] at hsepE
    exact (Polynomial.separable_map _).1 hsepE
  obtain ⟨c, ⟨p, hp, hpi⟩, ⟨q, hq, hqi⟩, hcN⟩ := hN4 k E hun σ hgen n γ hγ
  obtain ⟨z, hz, hw⟩ := exists_twConj_eq hA2 hA3 hun σ hgen δ h c γ hγreg hN ⟨p, hp⟩ ⟨q, hq⟩ hcN
  obtain ⟨hL4a, hL4b⟩ := hL4 k E hun σ hgen n γ c hγreg ⟨p, hp, hpi⟩ ⟨q, hq, hqi⟩ hcN
  obtain ⟨Rk, -, hRc, hRi⟩ := exists_doubleCoset_reps (Subgroup.centralizer {γ})
    (unitGL (n := Fin n) k) ∅ (by simp)
  obtain ⟨RE, hEc, hEi, hE3, hE4⟩ := exists_matching_reps incl (sigmaGL σ) (unitGL (n := Fin n) k)
    (unitGL (n := Fin n) E) γ c (h * z) δ (hincl n) (sigmaGL_incl' σ) hw hL4a hL4b
    (fun x => by
      have := hH3 _ (sigmaGL σ) (h * z) δ x
      rwa [hw] at this)
    (hL3 k E hun σ hgen n) Rk hRc hRi
  obtain ⟨hTa, hTb⟩ := hT
  have hKE : ∀ (g κ : GL (Fin n) E), κ ∈ unitGL (n := Fin n) E →
      (twConj (sigmaGL σ) (g * κ) δ ∈ unitGL (n := Fin n) E ↔
        twConj (sigmaGL σ) g δ ∈ unitGL (n := Fin n) E) := by
    intro g κ hκ
    rw [twConj_mul']
    show κ⁻¹ * twConj (sigmaGL σ) g δ * sigmaGL σ κ ∈ _ ↔ _
    rw [Subgroup.mul_mem_cancel_right _ ((hσK σ n κ).2 hκ),
      Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ hκ)]
  have hKk : ∀ (g κ : GL (Fin n) k), κ ∈ unitGL (n := Fin n) k →
      ((g * κ)⁻¹ * γ * (g * κ) ∈ unitGL (n := Fin n) k ↔ g⁻¹ * γ * g ∈ unitGL (n := Fin n) k) := by
    intro g κ hκ
    have e : (g * κ)⁻¹ * γ * (g * κ) = κ⁻¹ * (g⁻¹ * γ * g) * κ := by group
    rw [e, Subgroup.mul_mem_cancel_right _ hκ, Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ hκ)]
  have hclosed : IsClosed ((Subgroup.centralizer {γ} : Subgroup (GL (Fin n) k)) :
      Set (GL (Fin n) k)) := by
    have e : ((Subgroup.centralizer {γ} : Subgroup (GL (Fin n) k)) : Set (GL (Fin n) k)) =
        {t | t * γ = γ * t} := by
      ext t
      exact Subgroup.mem_centralizer_singleton_iff
    rw [e]
    haveI := t2Space_general_linear_group k n
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hcommE : ∀ a ∈ twCent (sigmaGL σ) δ, ∀ b ∈ twCent (sigmaGL σ) δ, a * b = b * a := by
    intro a ha b hb
    have ha' := conj_twCent_mem_centralizer (sigmaGL σ) (sigmaGL_pow_finrank σ) hN ha
    have hb' := conj_twCent_mem_centralizer (sigmaGL σ) (sigmaGL_pow_finrank σ) hN hb
    have e := centralizer_comm hA1 (incl γ) hsepE ha' hb'
    calc a * b = h * ((h⁻¹ * a * h) * (h⁻¹ * b * h)) * h⁻¹ := by group
      _ = h * ((h⁻¹ * b * h) * (h⁻¹ * a * h)) * h⁻¹ := by rw [e]
      _ = b * a := by group
  have eE := hH2 E n μE (twCent (sigmaGL σ) δ) μδ hμE (hTb k E hun σ hgen n δ) hcommE hμδ
    (fun g => unitFn (n := Fin n) E (twConj (sigmaGL σ) g δ))
    (measurable_unitFn_comp _ (hTa E n).2.2.1 _ (fun g κ hκ hx => (hKE g κ hκ).2 hx))
    (fun a ha g => by
      show unitFn (n := Fin n) E _ = unitFn (n := Fin n) E _
      rw [twConj_mul_left _ _ ha])
    (fun g κ hκ => unitFn_congr' (hKE g κ hκ)) RE hEc hEi
  have ek := hH2 k n μk (Subgroup.centralizer {γ}) μγ hμk hclosed
    (fun a ha b hb => centralizer_comm hA1 γ hγreg ha hb) hμγ
    (fun g => unitFn (n := Fin n) k (g⁻¹ * γ * g))
    (measurable_unitFn_comp _ (hTa k n).2.2.1 _ (fun g κ hκ hx => (hKk g κ hκ).2 hx))
    (fun t ht g => by
      have e : (t * g)⁻¹ * γ * (t * g) = g⁻¹ * γ * g := by
        have := Subgroup.mem_centralizer_singleton_iff.1 ht
        calc (t * g)⁻¹ * γ * (t * g) = g⁻¹ * (t⁻¹ * (γ * t)) * g := by group
          _ = g⁻¹ * (t⁻¹ * (t * γ)) * g := by rw [this]
          _ = _ := by group
      show unitFn (n := Fin n) k _ = unitFn (n := Fin n) k _
      rw [e])
    (fun g κ hκ => unitFn_congr' (hKk g κ hκ)) Rk hRc hRi
  rw [twOrbIntegral, orbIntegral, eE, ek, hE1, hk1]
  refine tsum_match RE Rk {r | r ∈ Rk ∧ r⁻¹ * γ * r ∈ unitGL (n := Fin n) k} (fun r hr => hr.1)
    (fun r => h * z * incl r)
    (fun a => unitFn (n := Fin n) E (twConj (sigmaGL σ) a δ) * 1 /
      μδ {x : twCent (sigmaGL σ) δ | a⁻¹ * (x : GL (Fin n) E) * a ∈ unitGL (n := Fin n) E})
    (fun b => unitFn (n := Fin n) k (b⁻¹ * γ * b) * 1 /
      μγ {t : Subgroup.centralizer {γ} | b⁻¹ * (t : GL (Fin n) k) * b ∈ unitGL (n := Fin n) k})
    ?_ (fun t ht => (hE3 t ht.1 ht.2).1) ?_ ?_ ?_
  · intro a _ b _ e
    exact incl_injective' (mul_left_cancel e)
  · intro a ha hne
    have hs : twConj (sigmaGL σ) a δ ∈ unitGL (n := Fin n) E := by
      by_contra hn
      apply hne
      rw [unitFn_of_notMem' hn]
      simp
    obtain ⟨r, hr, hr1, e⟩ := hE4 a ha hs
    exact ⟨r, ⟨hr, hr1⟩, e.symm⟩
  · intro b hb hne
    refine ⟨hb, ?_⟩
    by_contra hn
    apply hne
    rw [unitFn_of_notMem' hn]
    simp
  · intro t ht
    rw [unitFn_of_mem' (hE3 t ht.1 ht.2).2, unitFn_of_mem' ht.2,
      hH4 k E hun σ hgen n δ γ h μδ μγ hreg hN hcomp t z hz]
end GlobalTheory.CompanionTheory.UnitFL
