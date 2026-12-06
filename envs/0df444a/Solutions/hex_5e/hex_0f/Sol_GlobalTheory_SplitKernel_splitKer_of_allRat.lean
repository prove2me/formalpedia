-- Prove2me | solution 1 for GlobalTheory.SplitKernel.splitKer_of_allRat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:10:14.549821+00:00
-- url     : https://prove2.me/submissions/63f95790-c164-4c9b-a56a-3709b389c8ce

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_86.hex_88.Thm_GlobalTheory_LinkLaw_linkLaw
import Theorems.hex_51.hex_4a.Thm_GlobalTheory_PlaceFinHt_finHt_of_good
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_PlaceFinHt_oact_natCast
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_PlaceFormPt_formPt_spec
import Theorems.hex_24.hex_ae.Thm_GlobalTheory_PlaceInt_MatAct_matV_laws
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_PlaceInt_evC_spec
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_PowGerm_univConv
import Theorems.hex_07.hex_37.Thm_GlobalTheory_PowGerm_univSt_holds
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_SplitKernel_descends_of_allRat
import Theorems.hex_cd.hex_6c.Thm_GlobalTheory_SplitKernel_exists_completion
import Theorems.hex_f4.hex_38.Thm_GlobalTheory_SplitKernel_isUnit_natCast_of_coprime
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_SplitKernel_kills_of_matV
import Theorems.hex_50.hex_c5.Thm_GlobalTheory_SplitKernel_mem_range_of_dense
import Theorems.hex_1f.hex_ca.Thm_GlobalTheory_SplitKernel_range_le_of_descends
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.SplitKernel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (n : ℕ) (mu mu' : Matrix (Fin n) (Fin n) (𝓞 E)) (k M : ℕ), Nat.Coprime k ℓ → 0 < M → mu' * mu = ((k * M : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) → AllRat Xo (xOf y) M → SplitKer B mu ∧ ∀ α ∈ kerM B mu, ∀ a : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∀ b, FormPt C (a b) (α b)) → ∀ b, (∃ j : ℕ, a b ^ (ℓ ^ j) = 1) := by
  intro E _ _ _ H Dw l Xo c inst hstar T io y C hC B hB ℓ hℓ hu n mu mu' k M hk hM hmu hrat
  have hfh := GlobalTheory.PlaceFinHt.finHt_of_good E H Dw l Xo c hstar T io y C hC B hB
  obtain ⟨p1, p2, -, p4, -⟩ := GlobalTheory.PlaceFormPt.formPt_spec E H Dw l Xo c hstar T io y C B hB
  refine ⟨fun Ω _ _ hinj χ hχ p => ?_, fun α hα a ha b => ?_⟩
  · obtain rfl := GlobalTheory.PowGerm.starSt E H inst hstar
    letI := H.starRing
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    obtain ⟨x, hx, hm⟩ := GlobalTheory.PowGerm.univConv T.V C.I.G.G _ C.xT
      (GlobalTheory.PowGerm.univSt_holds E H Dw l Xo c T io y C) _ (GlobalTheory.PowGerm.oneCol _)
    have hc := C.chartT
    have hf := C.frameT
    rw [← h1, ← h2] at hc
    rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at hf
    have hl := (GlobalTheory.LinkLaw.linkLaw E H T.V C.I.G _ B C.tgT C.xT C.eT C.wPT hc hf C.primT x hx hm).2 (M : 𝓞 E)
    obtain ⟨ψ, hψ, -, hkill⟩ := kills_of_matV B mu mu' k M (isUnit_natCast_of_coprime hk hu) hmu χ hχ p.1
    obtain ⟨U, σ, hd, hσ⟩ := exists_completion hx
    have hw := hσ _ _ hl Ω (χ.comp ψ) hkill
    rw [GlobalTheory.PlaceFinHt.oact_natCast, MonObj.comp_pow, Category.comp_id] at hw
    let j0 : T.Fr →+* Ω := IsFractionRing.lift hinj
    have hj0 : ∀ v, j0 (algebraMap T.V T.Fr v) = algebraMap T.V Ω v := fun v => IsFractionRing.lift_algebraMap hinj v
    obtain ⟨a, ha⟩ := descends_of_allRat C.I.m1 C.I.m2 hrat j0 (RingHom.ext hj0) _ hw
    obtain ⟨hint, hall⟩ := mem_range_of_dense (B.A.act (M : 𝓞 E)) (hfh M hM) (χ.comp ψ) hkill
    have := hall (fun m g => ?_) (MvPowerSeries.X (0, p.2))
    · rwa [AlgHom.comp_apply, hψ] at this
    · obtain ⟨s, hs⟩ := hd m g
      refine ⟨σ s, ?_, hs⟩
      obtain ⟨z, hz⟩ := range_le_of_descends U j0 _ a ha s
      have hz' : IsIntegral T.V z := by
        have := hint (σ s)
        rw [show (χ.comp ψ) (σ s) = j0 z from hz.symm] at this
        exact (isIntegral_algHom_iff (⟨j0, hj0⟩ : T.Fr →ₐ[T.V] Ω) j0.injective).1 this
      obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz'
      exact ⟨v, (hj0 v).symm.trans hz⟩
  · obtain ⟨j, M', hM', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' ℓ hℓ.ne_one
    have hN : IsUnit ((k * M' : ℕ) : T.V) := isUnit_natCast_of_coprime
      (Nat.Coprime.mul_left hk ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hM').symm) hu
    have hx : ∀ b i, MvPowerSeries.constantCoeff ((fun j => cpt (n := 0) (α j)) b i) ∈ maximalIdeal T.V :=
      fun b i => by simpa [cpt] using hα.1 b i
    obtain ⟨⟨χ, c1, c2⟩, -⟩ := evC_spec T.V (Fin n × Fin (chD C.ch)) (Fin 0 × Fin (chD C.ch)) Unit
      (fun s => cpt (n := 0) (α s.1) s.2) (fun s => hx s.1 s.2)
    obtain ⟨ψ, hψ, hψ', hkill⟩ := kills_of_matV B mu mu' (k * M') (ℓ ^ j) hN
      (by rw [hmu]; congr 2; ring) χ (fun b i => by
        rw [← c2]
        exact ((MatAct.matV_laws T.V _ _ B n 0 mu mu _ _ hx hx).2.2.2.2.1 b i).trans
          (congrFun (congrFun hα.2 b) i)) b
    have hz : (cpt 0 : Pt T.V 0 (chD C.ch)) = compV (B.A.act ((ℓ ^ j : ℕ) : 𝓞 E)) (cpt (α b)) := by
      funext i
      have e := (evC_spec T.V (Fin 1 × Fin (chD C.ch)) (Fin n × Fin (chD C.ch)) (Fin 0 × Fin (chD C.ch))
        (fun p => (![pt T.V (chD C.ch) b] : Fin 1 → Pt T.V n (chD C.ch)) p.1 p.2)
        (fun p => by simp [pt])).2.2.2 (fun s => cpt (n := 0) (α s.1) s.2) (fun s => hx s.1 s.2)
        (B.A.act ((ℓ ^ j : ℕ) : 𝓞 E) i)
      have e' := hkill i
      rw [← hψ', ← c2] at e'
      have e'' := e'.symm.trans e
      refine ((map_zero _).trans e'').trans ?_
      unfold compV evV
      congr 1
      funext p
      rw [c2]
      obtain ⟨z, q⟩ := p
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact c1 (b, q)
    refine ⟨j, ?_⟩
    have := (p2 _ _ _ _ (p4 _ _ _ _ (ha b) hz) p1).2 rfl
    rwa [GlobalTheory.PlaceFinHt.oact_natCast, MonObj.comp_pow, Category.comp_id] at this
