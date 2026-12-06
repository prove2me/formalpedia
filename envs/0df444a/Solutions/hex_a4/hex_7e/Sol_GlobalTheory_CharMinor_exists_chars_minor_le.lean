-- Prove2me | solution 1 for GlobalTheory.CharMinor.exists_chars_minor_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:48:54.23634+00:00
-- url     : https://prove2.me/submissions/46cd5bbc-11e5-4ae2-bd1c-3621aff897fe

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Definitions.hex_7e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationIntegersPadicComplete
import Definitions.hex_6d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyUniformisedFormalChartAlgebraicPoint
import Definitions.hex_70.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceUOfFrobeniusOrbit
import Definitions.hex_4f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspace
import Theorems.hex_19.hex_37.Thm_Formalism_L2_FormalSeriesBounds_embIntSt_holds
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_CharMinor_colength_bound
import Theorems.hex_2a.hex_91.Thm_GlobalTheory_CharMinor_exists_minor_le
import Theorems.hex_68.hex_3c.Thm_GlobalTheory_CharMinor_isCh_map
import Theorems.hex_88.hex_40.Thm_GlobalTheory_CharMinor_span_res_eq
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_79.hex_cb.Thm_GlobalTheory_ValExp_exists_mulVal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharMinor
theorem solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ¬ (V.l : ℤ) ∣ NumberField.discr E → ∀ (d : ℕ) [NeZero d] (tau : ZMod d → (E →+* ℂ)), Function.Injective tau → FrobOrd V io ι tau → ∀ (s : ZMod d) (n : ℕ) (w : Fin n → Fin (Dw.mult (tau s)) → C), IsSat V w → ∃ χ : Fin n → PS C 1 (chD C3.ch), (∀ ρ, IntS V (χ ρ) ∧ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.IsCh Y.B.G.F (χ ρ)) ∧ V.v (Matrix.of fun ρ q : Fin n => ∑ x, (∑ i, ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.dl (χ ρ) i * ι (chartUnitVectors C3 ⟨tau s, x⟩ i)) * w q x).det ≤ (((∑' i : ℕ, ((V.l : ℝ) ^ (-((i : ℝ) + 1))) * (Dw.mult (ComplexEmbedding.conjugate (tau (s + ((i + 1 : ℕ) : ZMod d)))) : ℝ)) : ℝ) : WithTop ℝ) := by
  intro hU E _ _ _ H Dw lv Xo c inst hstar
  obtain rfl : inst = H.starRing := GlobalTheory.PowGerm.starSt E H inst hstar
  letI := H.starRing
  intro T io y C3 C _ _ V ι hι k Y hY hy hdisc d _ tau htau hfrob s n w hw
  haveI := Y.algClosed
  haveI : Fact V.l.Prime := ⟨V.l_prime⟩
  obtain ⟨vm, hT, h0, h1, hle, hlt, hcpl, ⟨hzp⟩⟩ := GlobalTheory.ValExp.exists_mulVal C V Y.cpl
  have hv := Valuation.integer.integers vm
  let ιO : T.V →+* vm.integer := (ι.comp (algebraMap T.V T.Fr)).codRestrict vm.integer
    fun t => (hle _).2 (embIntSt_holds T C V ι hι t)
  have hl0 : ((V.l : ℕ) : T.Fr) ≠ 0 := by exact_mod_cast V.l_prime.ne_zero
  have hvl : (vV T.V ((V.l : ℕ) : T.Fr) : ℝ) ≠ 0 := by
    intro h
    have := hι _ hl0
    rw [map_natCast, V.v_l, h, div_zero] at this
    exact one_ne_zero (by exact_mod_cast this : (1 : ℝ) = 0)
  have hval : ∀ x : T.Fr, x ≠ 0 → (vm (ι x) : ℝ) =
      (vm (V.l : C) : ℝ) ^ ((vV T.V x : ℝ) / (vV T.V (V.l : T.Fr) : ℝ)) := by
    intro x hx
    obtain ⟨t, ht1, ht2⟩ := hT (ι x) ((map_ne_zero ι).2 hx)
    rw [hι x hx] at ht1
    rw [ht2, WithTop.coe_injective ht1]
  have hloc : IsLocalHom ιO := ⟨fun a ha => by
    have h2 : vm (ι (algebraMap T.V T.Fr a)) = 1 := hv.isUnit_iff_valuation_eq_one.1 ha
    have ha0 : algebraMap T.V T.Fr a ≠ 0 := by
      intro h; rw [h, map_zero, map_zero] at h2; exact zero_ne_one h2
    have h3 := hval _ ha0
    rw [h2, NNReal.coe_one, eq_comm, ← Real.rpow_zero (vm (V.l : C) : ℝ),
      Real.rpow_right_inj h0 h1.ne, div_eq_zero_iff, or_iff_left hvl, Int.cast_eq_zero] at h3
    have h4 : valV T.V (algebraMap T.V T.Fr a) = 1 := by
      have h5 := WithZero.exp_log (valV_ne_zero (V := T.V) ha0)
      unfold vV at h3
      rw [neg_eq_zero] at h3
      rw [← h5, h3, WithZero.exp_zero]
    by_contra hna
    have h6 : valV T.V (algebraMap T.V T.Fr a) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem _ a).2 hna
    exact h6.ne h4⟩
  have hnu : Fact (¬ IsUnit ((V.l : ℕ) : vm.integer)) := ⟨by
    rw [hv.isUnit_iff_valuation_eq_one, map_natCast]
    intro h; rw [h] at h1; simp at h1⟩
  let X : GlobalTheory.CharDepth.ValExt T V.l :=
    { C := C, v := vm, O := vm.integer, ints := hv, nonunit := hnu, cpl := hcpl, zp := hzp, ι := ιO,
      ι_local := hloc, ιF := ι, comp := fun _ => rfl, val := hval }
  obtain ⟨xs, ⟨N, u, hu, hlen⟩, hB⟩ := colength_bound V.l (hU V.l) Y.l_odd E H Dw lv Xo c T io y C3 X hy hdisc d
    tau htau (fun s x => (hlt _).2 (hfrob s x)) s
  rw [span_res_eq] at hlen
  obtain ⟨g, hg⟩ := exists_minor_le V vm hT h0 h1 hle _ xs hlen _ hB w hw
  have hF : Y.B.G.F = fun i => MvPowerSeries.map (algebraMap vm.integer C) (MvPowerSeries.map ιO (C3.FT i)) := by
    funext i
    rw [hY.F i, show (a3B C3).G.F i = _ from C3.gen.1.1 i]
    rfl
  refine ⟨fun ρ => MvPowerSeries.map (algebraMap vm.integer C) (u (g ρ)), fun ρ => ⟨fun μ => ?_, ?_⟩, ?_⟩
  · exact (hle _).1 (MvPowerSeries.coeff μ (u (g ρ))).2
  · rw [hF]
    refine isCh_map _ _ (fun i => ?_) _ (hu (g ρ))
    apply Subtype.ext
    have := Y.B.G.const i
    rw [hF] at this
    exact this
  · refine le_of_eq_of_le ?_ hg
    congr 2
    ext ρ q
    rw [Matrix.of_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Matrix.of_apply, ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.res, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Eq.trans ?_ (map_sum (algebraMap vm.integer C) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show chartUnitVectors C3 ⟨tau s, x⟩ i = _ from C3.gen.1.2.2.2.2.2.2 _ i, mul_comm]
    rfl
