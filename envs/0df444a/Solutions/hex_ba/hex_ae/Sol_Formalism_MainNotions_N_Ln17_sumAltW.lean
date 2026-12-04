-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.sumAltW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:07.087475+00:00
-- url     : https://prove2.me/submissions/bf3aad6f-93ec-41dc-a79f-5654e0f97841

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_3c.hex_a8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcPropositionAlternative
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_cd.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSetupTheorem
import Definitions.hex_22.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthBoundTheorem
import Definitions.hex_64.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CocycleClassesExponent
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Definitions.hex_f3.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenLeOneOfNoThick
import Definitions.hex_65.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_JumpsOfSurjectiveLatticeMap
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Theorems.hex_62.hex_82.Thm_Formalism_MainNotions_N_Ln17_split_sum
import Theorems.hex_a0.hex_93.Thm_Formalism_MainNotions_N_Ln17_one_le_Sg
import Theorems.hex_91.hex_47.Thm_Formalism_MainNotions_N_Ln17_logb_hB_nonneg
import Theorems.hex_50.hex_f6.Thm_Formalism_MainNotions_N_Ln17_logb_le_Sg
import Theorems.hex_02.hex_be.Thm_Formalism_MainNotions_N_Ln17_bandI_nonneg
import Theorems.hex_85.hex_52.Thm_Formalism_CoboundaryTransfers_liftsAt_mono
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_70.hex_52.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_split
import Theorems.hex_24.hex_33.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAb_split
import Theorems.hex_01.hex_d5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LiftsAt_liftsAt_mono
import Theorems.hex_40.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_arc_proposition_alternative
import Theorems.hex_ba.hex_6b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_arc_setup_theorem
import Theorems.hex_ba.hex_3a.Thm_Formalism_MainNotions_N_Ln17_arc_len_le_one_of_no_thick
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_N_Ln17_arc_length_bound_theorem
import Theorems.hex_c1.hex_84.Thm_Formalism_MainNotions_N_Ln17_cocycle_classes_exponent
import Theorems.hex_d5.hex_4e.Thm_Formalism_MainNotions_N_Ln17_kappa_le_of_alternating
import Theorems.hex_54.hex_99.Thm_Formalism_MainNotions_N_Ln17_ro_le_arc_len
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_59.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
open Formalism.MainNotions.N.FrobeniusPowerSeries (LiftsAt InFF InLpp)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution [Fintype (K →ₐ[Qp] LL)] [NeZero n] [FiniteDimensional Qp LL] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n) {CR : ℝ}
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} (co : CoresW W CR Pt)
    {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ f b w S η m up size Mi hi)
    (hAlt : Alt b η up size) (Cb : ℝ) (hCb : 2 ≤ Cb)
    (hsm : (¬ ∃ i, Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i) ∨ 40 * Sg PD.p b w S η size ≤ (b : ℝ) / 4) :
    ∃ (e : ℕ) (Z : Finset (G → T₂.V)),
      (e : ℝ) ≤ 55 * Sg PD.p b w S η size + 13 * S + η * bandI PD.p b w S η size Cb ∧
      Z.card ≤ 4 * n * m ∧ (∀ z ∈ Z, z ∈ latticeFiniteCocycles PD T₂.L) ∧ ExpIn PD f Z e := by
  have hl : 11 ≤ PD.p := hB.1
  have hS := hB.2.1
  have hcase := hS.1
  obtain ⟨hOK, hW₁, hW₂, hsumlen, hlen3, -, hσ, rr, hrr, hkF, hY⟩ :=
    Formalism.MainNotions.N.FrobeniusPowerSeries.arc_setup_theorem W hcase f hB CR co.wr co.dc (co.jq T₁ T₂ f hS.2.1) co.cj
  have hsg1 := one_le_Sg PD.p b w S η size (by omega)
  have hbd0 := bandI_nonneg PD.p b w S η size Cb
  obtain ⟨E₁, hE₁def⟩ : ∃ E₁ : ℕ,
      E₁ = ⌊40 * Sg PD.p b w S η size + η * bandI PD.p b w S η size Cb⌋₊ := ⟨_, rfl⟩
  have hη0 : (0 : ℝ) ≤ η * bandI PD.p b w S η size Cb := mul_nonneg (Nat.cast_nonneg η) hbd0
  have hE₁le : (E₁ : ℝ) ≤ 40 * Sg PD.p b w S η size + η * bandI PD.p b w S η size Cb := by
    rw [hE₁def]; exact Nat.floor_le (by linarith)
  have hσE : (arcOf b w S η up size).σ PD.p ≤ E₁ := by
    rw [hE₁def]; apply Nat.le_floor; linarith
  have hscope : ∀ c ∈ (arcOf b w S η up size).cuts, (arcOf b w S η up size).len c ≤ 2 ∨
      40 * Sg PD.p b w S η size ≤ (b : ℝ) / 4 := by
    intro c _
    rcases hsm with h | h
    · left; exact (arc_len_le_one_of_no_thick b w S η up size h c).trans (by norm_num)
    · right; exact h
  have hARC : ∀ c ∈ (arcOf b w S η up size).cuts, ∀ (d : ℕ) (bb : Fin d → W.DD T₂)
      (sol : Fin d → ℕ → Fin d → LL),
      IsHor W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) bb sol → ∀ k₀,
      InLpp W (arcOf b w S η up size) T₂ c bb k₀ → ∀ f', InFF W (arcOf b w S η up size) c f' →
      LiftsAt W (arcOf b w S η up size) f c bb sol k₀ f' E₁ := by
    intro c hc d bb sol hbb k₀ hk₀ f' hf'
    obtain ⟨e₁, he₁, hL⟩ := Formalism.MainNotions.N.FrobeniusPowerSeries.arc_proposition_alternative W hcase f hB CR co.wr hW₁ hW₂ co.H co.Tr co.relay co.arc
      co.arcL co.nn co.sat co.satP co.kLev co.r2 co.hO co.hOv co.inj co.P2 co.P9 co.pi0 co.sec co.gl co.hf co.fl rr hrr hkF c hc bb sol
      hbb k₀ hk₀ f' hf' Pt co.P3 co.P4 co.ptEx co.c4 co.P5 Cb hCb hAlt (hscope c hc)
    exact Formalism.MainNotions.N.FrobeniusPowerSeries.LiftsAt.liftsAt_mono _ _ _ _ _ _ _ (hE₁def ▸ Nat.le_floor he₁) hL
  have hm : ∀ i, ((arcOf b w S η up size).ty i).thick →
      Formalism.MainNotions.TruncatedSeriesCountingBounds.lowCount W T₂ i (arcOf b w S η up size).η ≤ m := fun i _ => hS.2.2.2.2.1 i
  have hcut := fun c (hc : c ∈ (arcOf b w S η up size).cuts) => arc_length_bound_theorem W hcase co.l5 co.hO co.hOv
    co.inj co.relay co.arc co.nn co.univ co.kLev co.kMod co.P2 co.P9 co.pi0 (arcOf b w S η up size) hOK
    f hS.2.1 hW₁ hW₂ m hm c hc E₁ hσE (hARC c hc)
  choose! Zc hZcard hZH1 hZmain using hcut
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ, κ = (arcOf b w S η up size).cuts.sup
      (kapC PD.p (arcOf b w S η up size)) := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = (arcOf b w S η up size).σ PD.p + κ + E₁ := ⟨_, rfl⟩
  have hcutE : ∀ c ∈ (arcOf b w S η up size).cuts, ∀ (w' : W.DD T₂) (x : LatticeCohomology T₂.L),
      InI W T₂ c w' →
      InFP W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) ((arcOf b w S η up size).len c) 1
        (abelian₂ W (arcOf b w S η up size) c ((arcOf b w S η up size).len c) • w') →
      (∀ (d : ℕ) (bb : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL),
        IsHor W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) bb sol →
        PoleOK W (arcOf b w S η up size) T₂ c bb sol w') →
      IsRho W (arcOf b w S η up size) T₂ c w' x →
      (((PD.p : ℕ) : O) ^ E) • x ∈ (latticeFiniteCohomology PD T₁.L).map f.H1map ⊔
        Submodule.span O (((arcOf b w S η up size).cuts.biUnion Zc : Finset _) : Set (LatticeCohomology T₂.L)) := by
    intro c hc w' x h1 h2 h3 h4
    have h := hZmain c hc w' x h1 h2 h3 h4
    have hk : kapC PD.p (arcOf b w S η up size) c ≤ κ :=
      hκdef ▸ Finset.le_sup (f := kapC PD.p (arcOf b w S η up size)) hc
    have hE : E = ((arcOf b w S η up size).σ PD.p + kapC PD.p (arcOf b w S η up size) c + E₁) +
        (κ - kapC PD.p (arcOf b w S η up size) c) := by rw [hEdef]; omega
    have hsub : ((Zc c : Finset _) : Set (LatticeCohomology T₂.L)) ⊆
        (((arcOf b w S η up size).cuts.biUnion Zc : Finset _) : Set (LatticeCohomology T₂.L)) := fun z hz =>
      Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_coe.1 hz⟩)
    rw [hE, pow_add, mul_comm, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    exact SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono hsub) ((latticeFiniteCohomology PD T₁.L).map f.H1map)) h
  have hsp := split_sum W hcase co.l5 co.split co.ext (arcOf b w S η up size) hOK f hS.2.1.2.1 hW₂ rr
    hY E Zc hcutE
  have hZH1' : ∀ z ∈ (arcOf b w S η up size).cuts.biUnion Zc, z ∈ latticeFiniteCohomology PD T₂.L := by
    intro z hz
    obtain ⟨c, hc, hz'⟩ := Finset.mem_biUnion.1 hz
    exact hZH1 c hc z hz'
  obtain ⟨Z, hZc, hZf, hZe⟩ := cocycle_classes_exponent f (rr + 2 * (arcOf b w S η up size).σ PD.p + E) _ hZH1' hsp
  refine ⟨rr + 2 * (arcOf b w S η up size).σ PD.p + E, Z, ?_, ?_, hZf, hZe⟩
  ·
    have hlg := logb_le_Sg PD.p b w S η size
    have hlg0 := logb_hB_nonneg PD.p b w S η size (by omega)
    have hκ : (κ : ℝ) ≤ 13 * S + 3 * Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + 3 := by
      have h0 : 0 ≤ 13 * (S : ℝ) + 3 * Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + 3 := by
        have := Nat.cast_nonneg (α := ℝ) S; linarith
      have : κ ≤ ⌊13 * (S : ℝ) + 3 * Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + 3⌋₊ := by
        rw [hκdef]
        apply Finset.sup_le
        intro c hc
        apply Nat.le_floor
        exact kappa_le_of_alternating PD.p hl b w S η up size hB.2.2.2.2.1 hB.2.2.1 hS.2.2.2.2.2.1 hAlt hS.2.2.1 c hc (hlen3 hAlt c hc)
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h0)
    rw [hEdef]
    push_cast
    linarith
  ·
    refine hZc.trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ c ∈ (arcOf b w S η up size).cuts, (Zc c).card
        ≤ ∑ c ∈ (arcOf b w S η up size).cuts, 4 * m * (arcOf b w S η up size).len c := by
          apply Finset.sum_le_sum
          intro c hc
          refine (hZcard c hc).trans ?_
          have h1 := ro_le_arc_len (arcOf b w S η up size) c
          have h2 := hlen3 hAlt c hc
          have : Formalism.MainNotions.LocalTheoryWindows.ro (arcOf b w S η up size).ty (arcOf b w S η up size).len c *
              ((arcOf b w S η up size).len c + 1) ≤ 4 * (arcOf b w S η up size).len c := by nlinarith
          calc m * Formalism.MainNotions.LocalTheoryWindows.ro (arcOf b w S η up size).ty (arcOf b w S η up size).len c *
                ((arcOf b w S η up size).len c + 1)
              = m * (Formalism.MainNotions.LocalTheoryWindows.ro (arcOf b w S η up size).ty (arcOf b w S η up size).len c *
                ((arcOf b w S η up size).len c + 1)) := by ring
            _ ≤ m * (4 * (arcOf b w S η up size).len c) := Nat.mul_le_mul_left m this
            _ = 4 * m * (arcOf b w S η up size).len c := by ring
      _ = 4 * m * ∑ c ∈ (arcOf b w S η up size).cuts, (arcOf b w S η up size).len c := by
          rw [Finset.mul_sum]
      _ = 4 * n * m := by rw [hsumlen]; ring
end Formalism.MainNotions.N.Ln17
