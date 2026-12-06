-- Prove2me | solution 1 for GlobalTheory.T.flag_adjacent_swap_square_system
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:21:11.655746+00:00
-- url     : https://prove2.me/submissions/0fa3684e-b518-4595-86f6-7ca35f109cd7

import Mathlib
import Definitions.hex_c3.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystem
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_82.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystemStatement
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top
import Theorems.hex_22.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_basePart_flagPt
import Theorems.hex_21.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_exactAt_flagPt
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_6b.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_pullback_pullback
import Theorems.hex_e6.hex_1e.Thm_GlobalTheory_T_base_vector_properties
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_T_flag_adjacent_rows_analytic
import Theorems.hex_ee.hex_b5.Thm_GlobalTheory_T_flag_adjacent_rows_base_metric
import Theorems.hex_3b.hex_71.Thm_GlobalTheory_T_flag_adjacent_rows_log_resolution
import Theorems.hex_78.hex_19.Thm_GlobalTheory_T_flag_adjacent_rows_resolution
import Theorems.hex_12.hex_8b.Thm_GlobalTheory_T_flag_adjacent_twisted_resolution_fifth
import Theorems.hex_01.hex_4d.Thm_GlobalTheory_T_flag_adjacent_twisted_resolution_fourth
import Theorems.hex_dd.hex_9f.Thm_GlobalTheory_T_flag_adjacent_twisted_resolution_seventh
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_T_flag_adjacent_twisted_resolution_third
import Theorems.hex_0a.hex_e6.Thm_GlobalTheory_T_flag_analytic_bad_locus_null
import Theorems.hex_14.hex_6a.Thm_GlobalTheory_T_flag_analytic_dimension_count
import Theorems.hex_2a.hex_cd.Thm_GlobalTheory_T_flag_analytic_plucker_column_swap
import Theorems.hex_09.hex_c6.Thm_GlobalTheory_T_flag_analytic_projection_bijective
import Theorems.hex_0b.hex_4a.Thm_GlobalTheory_T_flag_analytic_space_nonempty
import Theorems.hex_ad.hex_ac.Thm_GlobalTheory_T_flag_dimension_complement_equiv
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_T_isClosed_section_boundary
import Theorems.hex_ac.hex_ff.Thm_GlobalTheory_T_log_resolution_fubini_study_positive
import Theorems.hex_68.hex_75.Thm_GlobalTheory_T_lower_unipotent_family_analytic
import Theorems.hex_39.hex_d8.Thm_GlobalTheory_T_lower_unipotent_orbit_equality
import Theorems.hex_9f.hex_2b.Thm_GlobalTheory_T_null_set_image_under_holoMap
import Theorems.hex_b5.hex_c9.Thm_GlobalTheory_T_snc_adapted_atlas_projection
import Theorems.hex_bb.hex_00.Thm_GlobalTheory_T_two_map_pullback_energy
import Theorems.hex_10.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__ne_cee9c8bea7a8
import Theorems.hex_fd.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__self_3dfec9f712a6
import Theorems.hex_8f.hex_39.Thm_ReciprocityTheory_AnForm_M_isDegreeOff_id
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
set_option maxHeartbeats 4000000
theorem fibre_charts : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∃ (U B : ℕ → Set (Fin d → ℂ)) (G : ℕ → (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (ΦY : ℕ → (Fin (d + 1) → ℂ) → FA.S.X) (ΦW : ℕ → (Fin (d + 2) → ℂ) → RW.X), (∀ m, IsOpen (U m)) ∧ (∀ m, MeasurableSet (B m) ∧ B m ⊆ U m) ∧ IsParamCover FA.S.A (fun m => {z | Fin.tail z ∈ U m}) (fun m => {z | Fin.tail z ∈ B m}) ΦY ∧ IsParamCover RW.A (fun m => {z | Fin.tail (Fin.tail z) ∈ U m}) (fun m => {z | Fin.tail (Fin.tail z) ∈ B m}) ΦW ∧ (∀ m (z : Fin (d + 1) → ℂ), Fin.tail z ∈ U m → ΦY m z ∉ bdry FA.S.s) ∧ ∀ m, IsFibreChart FA τ a ca cb q (U m) (G m) (ΦY m) (ΦW m) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb hdim RW q hq h0 h1 hinj
  have hj := M.j_le
  have hbN := b.2
  have hlt : ca < cb := by rw [Fin.lt_def]; omega
  have hblk : ((cb : ℕ) < N - j ↔ (ca : ℕ) < N - j) := by
    unfold lastCol at hca
    split_ifs at hca <;> omega
  obtain ⟨e⟩ := GlobalTheory.T.flag_dimension_complement_equiv Ψ N j n d τ ca cb hj hlt hblk hdim
  obtain ⟨lc1, lc2, lc3, lc4, lc5⟩ := GlobalTheory.T.lower_unipotent_family_analytic Ψ N j τ ca cb hlt hblk
  haveI hSne := GlobalTheory.T.flag_analytic_space_nonempty K ι Φ y Ψ N j M n d BM FA
  haveI hWne := GlobalTheory.T.flag_adjacent_twisted_resolution_third K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb RW
  have hpi := GlobalTheory.T.flag_analytic_projection_bijective K ι Φ y Ψ N j M n d BM FA
  have hgood := GlobalTheory.T.base_vector_properties K ι Φ y Ψ N j M n BM
  have hnot : ∀ z : (Σ k, ι k) → ℂ, z ∉ mcPts FA.Re.J := fun z => by
    rw [FA.J_top]; exact GlobalTheory.CompanionTheory.Ar.PB.Proj.not_mem_mcPts_top _
  have hRinj : ∀ x x', SameOrbit (FA.Re.R.lift x x) (FA.Re.R.lift x' x') → x = x' := fun x x' h =>
    FA.Re.R.inj x x' (hnot _) h
  have hWinj : ∀ x x', SameOrbit (RW.lift x x) (RW.lift x' x') → x = x' := fun x x' h =>
    RW.inj x x' (GlobalTheory.CompanionTheory.Ar.PB.Proj.not_mem_mcPts_top _) h
  let base : (Fin d → ℂ) → Fin n → ℂ := fun w i => w (e.symm (Sum.inl i))
  let cc : (Fin d → ℂ) → FC.CIdx Ψ N j τ ca cb → ℂ := fun w c => w (e.symm (Sum.inr c))
  let mk : (Fin n → ℂ) → (FC.CIdx Ψ N j τ ca cb → ℂ) → Fin d → ℂ := fun u c i => Sum.elim u c (e i)
  have base_mk : ∀ u c, base (mk u c) = u := fun u c => by
    funext i; simp [base, mk]
  have cc_mk : ∀ u c, cc (mk u c) = c := fun u c => by
    funext i; simp [cc, mk]
  have base_cont : Continuous base := continuous_pi fun i => continuous_apply _
  have base_an : AnalyticOnNhd ℂ base Set.univ := fun w _ =>
    AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (e.symm (Sum.inl i))).analyticAt w
  have cc_an : AnalyticOnNhd ℂ cc Set.univ := fun w _ =>
    AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (e.symm (Sum.inr i))).analyticAt w
  let Hh : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun τ' w => FC.Lc τ ca cb (cc w) τ'
  have hclosed : IsClosed (bdry BM.s) := GlobalTheory.T.isClosed_section_boundary _ _ BM.Rb.A BM.L BM.s BM.sec
  have hOd : ∀ l, IsOpen (BM.O l \ bdry BM.s) := fun l => (BM.O_open l).sdiff hclosed
  let Ut : Fin BM.Rb.A.n → Fin BM.q → Set (Fin d → ℂ) := fun kb l =>
    {w | base w ∈ (BM.Rb.A.chart kb).target ∧ (BM.Rb.A.chart kb).symm (base w) ∈ BM.O l \ bdry BM.s}
  let bpt : Fin BM.Rb.A.n → (Fin d → ℂ) → BM.Rb.X := fun kb w => (BM.Rb.A.chart kb).symm (base w)
  have hUo : ∀ kb l, IsOpen (Ut kb l) := fun kb l => by
    have h1 := (BM.Rb.A.chart kb).continuousOn_symm.isOpen_inter_preimage (BM.Rb.A.chart kb).open_target (hOd l)
    exact h1.preimage base_cont
  have hbpc : ∀ kb l, ContinuousOn (bpt kb) (Ut kb l) := fun kb l =>
    (BM.Rb.A.chart kb).continuousOn_symm.comp base_cont.continuousOn fun w hw => hw.1
  have hbpa : ∀ kb l k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bpt kb) (Ut kb l ∩ bpt kb ⁻¹' (BM.Rb.A.chart k).source) :=
    fun kb l k w hw => AnalyticAt.comp (g := BM.Rb.A.chart k ∘ (BM.Rb.A.chart kb).symm) (f := base)
      (BM.Rb.A.holo kb k _ ⟨hw.1.1, hw.2⟩) (base_an w trivial)
  have hfam := fun (kb : Fin BM.Rb.A.n) (l : Fin BM.q) =>
    GlobalTheory.T.flag_adjacent_twisted_resolution_fifth K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb RW q hq h0 h1 hinj l (Ut kb l) Hh (bpt kb) (hUo kb l)
      (fun τ' r s w _ => AnalyticAt.comp (g := fun c => FC.Lc τ ca cb c τ' r s) (f := cc) (lc2 τ' r s _ trivial) (cc_an w trivial))
      (hbpc kb l) (hbpa kb l) (fun w hw => ⟨hw.2, fun τ' => lc1 _ τ'⟩)
  choose ΦYt ΦWt hYc hYa hWc hWa hYs hWs using hfam
  obtain ⟨x₁⟩ := hSne
  obtain ⟨k₁, hk₁⟩ := BM.Rb.A.cover (FA.pr x₁)
  obtain ⟨l₁, hl₁⟩ := BM.O_cover (FA.pr x₁)
  haveI : Nonempty (Fin BM.Rb.A.n × Fin BM.q) := ⟨(k₁, l₁)⟩
  obtain ⟨tm, htm⟩ := exists_surjective_nat (Fin BM.Rb.A.n × Fin BM.q)
  let Ss : ℕ → Set BM.Rb.X := fun m => (BM.Rb.A.chart (tm m).1).source ∩ BM.O (tm m).2
  have hSo : ∀ m, IsOpen (Ss m) := fun m => (BM.Rb.A.chart (tm m).1).open_source.inter (BM.O_open _)
  let pc : ℕ → Set BM.Rb.X := fun m => Ss m \ ⋃ i ∈ Finset.range m, Ss i
  have hpc_dis : ∀ m m', m < m' → Disjoint (pc m) (pc m') := fun m m' hm =>
    Set.disjoint_left.2 fun x hx hx' => hx'.2 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hm)) hx.1)
  have hpc_cov : ∀ x, ∃ m, x ∈ pc m := fun x => by
    have hex : ∃ m, x ∈ Ss m := by
      obtain ⟨k, hk⟩ := BM.Rb.A.cover x
      obtain ⟨l, hl⟩ := BM.O_cover x
      obtain ⟨m, hm⟩ := htm (k, l)
      exact ⟨m, by simp only [Ss, hm]; exact ⟨hk, hl⟩⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, fun hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
    exact Nat.find_min hex (Finset.mem_range.1 hi) hxi
  let U : ℕ → Set (Fin d → ℂ) := fun m => Ut (tm m).1 (tm m).2
  let B : ℕ → Set (Fin d → ℂ) := fun m => U m ∩ bpt (tm m).1 ⁻¹' pc m
  have hBm : ∀ m, MeasurableSet (B m) := fun m => by
    have hpre : ∀ i, IsOpen (U m ∩ bpt (tm m).1 ⁻¹' Ss i) := fun i =>
      (hbpc _ _).isOpen_inter_preimage (hUo _ _) (hSo i)
    have : B m = (U m ∩ bpt (tm m).1 ⁻¹' Ss m) \ ⋃ i ∈ Finset.range m, (U m ∩ bpt (tm m).1 ⁻¹' Ss i) := by
      ext w
      constructor
      · rintro ⟨hU, hS, hn⟩
        exact ⟨⟨hU, hS⟩, fun h => hn (by
          obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 h
          exact Set.mem_iUnion₂.2 ⟨i, hi, hwi.2⟩)⟩
      · rintro ⟨⟨hU, hS⟩, hn⟩
        exact ⟨hU, hS, fun h => hn (by
          obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 h
          exact Set.mem_iUnion₂.2 ⟨i, hi, hU, hwi⟩)⟩
    rw [this]
    exact (hpre m).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun i _ => (hpre i).measurableSet)
  let ΦY : ℕ → (Fin (d + 1) → ℂ) → FA.S.X := fun m => ΦYt (tm m).1 (tm m).2
  let ΦW : ℕ → (Fin (d + 2) → ℂ) → RW.X := fun m => ΦWt (tm m).1 (tm m).2
  let Gm : ℕ → (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun m w r s =>
    minorIJ ((Hh τ w)ᴴ * BM.G (tm m).2 τ (bpt (tm m).1 w) * Hh τ w) (insert (![ca, cb] r) ((stepCols N j a).erase ca))
        (insert (![ca, cb] s) ((stepCols N j a).erase ca)) /
      minorIJ ((Hh τ w)ᴴ * BM.G (tm m).2 τ (bpt (tm m).1 w) * Hh τ w) ((stepCols N j a).erase ca) ((stepCols N j a).erase ca)
  have w_ext : ∀ w w' : Fin d → ℂ, base w = base w' → cc w = cc w' → w = w' := fun w w' h1 h2 => by
    funext i
    have hi : e.symm (e i) = i := e.symm_apply_apply i
    rcases hei : e i with u | c
    · rw [← hi, hei]; exact congrFun h1 u
    · rw [← hi, hei]; exact congrFun h2 c
  have tail1C : Continuous (Fin.tail : (Fin (d + 1) → ℂ) → Fin d → ℂ) := continuous_pi fun i => continuous_apply _
  have tail2C : Continuous (fun z : Fin (d + 2) → ℂ => (Fin.tail (Fin.tail z) : Fin d → ℂ)) :=
    continuous_pi fun i => continuous_apply _
  have hinjY : ∀ m, Set.InjOn (ΦY m) {z | Fin.tail z ∈ U m} := fun m z hz z' hz' heq => by
    have e1 : bpt (tm m).1 (Fin.tail z) = bpt (tm m).1 (Fin.tail z') := by
      rw [← (hYs _ _ z hz).1, ← (hYs _ _ z' hz').1]; exact congrArg FA.pr heq
    have e2 : base (Fin.tail z) = base (Fin.tail z') := (BM.Rb.A.chart (tm m).1).symm.injOn hz.1 hz'.1 e1
    obtain ⟨x₀, hx₀⟩ := hpi.2 (ΦY m z)
    have o1 := (hYs _ _ z hz).2 x₀ hx₀
    have o2 := (hYs _ _ z' hz').2 x₀ (hx₀.trans heq)
    rw [← e1] at o2
    have e3 := GlobalTheory.T.lower_unipotent_orbit_equality K ι Φ y Ψ N j M n BM (tm m).2 (bpt (tm m).1 (Fin.tail z)) hz.2.1
      (FC.Lca τ ca cb (cc (Fin.tail z)) (z 0)) (FC.Lca τ ca cb (cc (Fin.tail z')) (z' 0))
      (lc4 _ _) (lc4 _ _) (orbit_trans (orbit_symm o1) o2)
    obtain ⟨e4, e5⟩ := lc5 _ _ _ _ e3
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', w_ext _ _ e2 e4, e5]
  have hdisY : ∀ m m', m < m' → Disjoint (ΦY m '' {z | Fin.tail z ∈ B m}) (ΦY m' '' {z | Fin.tail z ∈ B m'}) :=
    fun m m' hm => Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', heq⟩ := hx'
      have e1 := (hYs _ _ z hz.1).1
      have e2 := (hYs _ _ z' hz'.1).1
      have hb1 : FA.pr (ΦY m z) ∈ pc m := by
        show FA.pr (ΦYt _ _ z) ∈ _
        rw [e1]; exact hz.2
      have hb2 : FA.pr (ΦY m z) ∈ pc m' := by
        rw [← heq]
        show FA.pr (ΦYt _ _ z') ∈ _
        rw [e2]; exact hz'.2
      exact Set.disjoint_left.1 (hpc_dis m m' hm) hb1 hb2
  have hnull_un : ∀ {e' : ℕ} {X' : Type} [TopologicalSpace X'] (A' : FinHolAtlas e' X') (Z : Fin BM.q → Set X'),
      (∀ l, IsNull A' (Z l)) → IsNull A' (⋃ l, Z l) := fun A' Z h k => by
    rw [Set.preimage_iUnion, Set.inter_iUnion]
    exact measure_iUnion_null fun l => h l k
  have hnull_mono : ∀ {e' : ℕ} {X' : Type} [TopologicalSpace X'] (A' : FinHolAtlas e' X') {Z Z' : Set X'},
      Z' ⊆ Z → IsNull A' Z → IsNull A' Z' := fun A' _ _ hs h k =>
    measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono hs)) (h k)
  refine ⟨U, B, Gm, ΦY, ΦW, fun m => hUo _ _, fun m => ⟨hBm m, Set.inter_subset_left⟩, ⟨fun m =>
    ⟨(hUo _ _).preimage tail1C, hYc _ _, hinjY m, hYa _ _⟩, fun m => ⟨(hBm m).preimage ?_, fun z hz => hz.1⟩, ?_, ?_⟩,
    ⟨fun m => ⟨(hUo _ _).preimage tail2C, hWc _ _, ?_, hWa _ _⟩, fun m => ⟨(hBm m).preimage ?_, fun z hz => hz.1⟩, ?_, ?_⟩,
    ?_, ?_⟩
  · exact tail1C.measurable
  · intro m m' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisY m m' h
    · exact (hdisY m' m h).symm
  · refine hnull_mono _ ?_ (GlobalTheory.T.null_set_image_under_holoMap (d + 1) FA.S.X FA.Re.R.X FA.S.A FA.Re.R.A FA.Re.π _ FA.Re.holo
      (hnull_un _ _ (GlobalTheory.T.flag_analytic_bad_locus_null K ι Φ y Ψ N j M n d BM FA)))
    intro x hx
    obtain ⟨x₀, rfl⟩ := hpi.2 x
    obtain ⟨m, hm⟩ := hpc_cov (FA.pr (FA.Re.π x₀))
    refine ⟨x₀, Set.mem_iUnion.2 ⟨(tm m).2, hm.1.2, ?_⟩, rfl⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, a', ho⟩ := GlobalTheory.T.flag_analytic_plucker_column_swap K ι Φ y Ψ N j M n d BM FA τ ca cb hlt hblk (tm m).2 x₀ hm.1.2 hcon.2
    have hbs := hm.1.1
    let w := mk ((BM.Rb.A.chart (tm m).1) (FA.pr (FA.Re.π x₀))) c
    have hbw : bpt (tm m).1 w = FA.pr (FA.Re.π x₀) := by
      show (BM.Rb.A.chart (tm m).1).symm (base w) = _
      rw [base_mk]; exact (BM.Rb.A.chart (tm m).1).left_inv hbs
    have hwU : w ∈ U m := ⟨by
      show base w ∈ _
      rw [base_mk]; exact (BM.Rb.A.chart (tm m).1).map_source hbs, by
      show bpt (tm m).1 w ∈ _
      rw [hbw]; exact ⟨hm.1.2, hcon.1⟩⟩
    have hzt : Fin.tail (Fin.cons a' w : Fin (d + 1) → ℂ) = w := Fin.tail_cons _ _
    have hz : Fin.tail (Fin.cons a' w : Fin (d + 1) → ℂ) ∈ U m := by rw [hzt]; exact hwU
    obtain ⟨x₁', hx₁'⟩ := hpi.2 (ΦY m (Fin.cons a' w))
    have o := (hYs _ _ _ hz).2 x₁' hx₁'
    rw [hzt] at o
    have o' : SameOrbit (FA.Re.R.lift x₁' x₁') (FC.flagPt M (BM.F (tm m).2) (FC.bvec BM (tm m).2 (bpt (tm m).1 w))
      (FC.Lca τ ca cb (cc w) a')) := o
    rw [hbw, cc_mk] at o'
    have e1 : x₁' = x₀ := hRinj _ _ (orbit_trans o' (orbit_symm ho))
    refine hx (Set.mem_iUnion.2 ⟨m, Fin.cons a' w, ?_, by rw [← hx₁', e1]⟩)
    show Fin.tail (Fin.cons a' w : Fin (d + 1) → ℂ) ∈ B m
    rw [hzt]
    refine ⟨hwU, ?_⟩
    show bpt (tm m).1 w ∈ pc m
    rw [hbw]; exact hm
  · intro z hz z' hz' heq
    have e0 := (hWs _ _ z hz).2
    have e0' := (hWs _ _ z' hz').2
    have hq0 : ΦY m (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = ΦY m (Fin.cons (z' 0) (Fin.tail (Fin.tail z'))) := by
      have := congrArg (q 0) heq
      rwa [show q 0 (ΦW m z) = _ from e0.1, show q 0 (ΦW m z') = _ from e0'.1] at this
    have hq1 : ΦY m (Fin.tail z) = ΦY m (Fin.tail z') := by
      have := congrArg (q 1) heq
      rwa [show q 1 (ΦW m z) = _ from e0.2, show q 1 (ΦW m z') = _ from e0'.2] at this
    have t1 := hinjY m (x₁ := (Fin.cons (z 0) (Fin.tail (Fin.tail z)) : Fin (d + 1) → ℂ))
      (x₂ := (Fin.cons (z' 0) (Fin.tail (Fin.tail z')) : Fin (d + 1) → ℂ))
      (by show Fin.tail (Fin.cons (z 0) (Fin.tail (Fin.tail z)) : Fin (d + 1) → ℂ) ∈ U m
          rw [Fin.tail_cons]; exact hz)
      (by show Fin.tail (Fin.cons (z' 0) (Fin.tail (Fin.tail z')) : Fin (d + 1) → ℂ) ∈ U m
          rw [Fin.tail_cons]; exact hz') hq0
    have t2 := hinjY m (x₁ := Fin.tail z) hz hz' hq1
    have t3 : z 0 = z' 0 := by simpa using congrFun t1 0
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', t2, t3]
  · exact tail2C.measurable
  · intro m m' hne
    have key : ∀ m m', m < m' → Disjoint (ΦW m '' {z | Fin.tail (Fin.tail z) ∈ B m})
        (ΦW m' '' {z | Fin.tail (Fin.tail z) ∈ B m'}) := fun m m' hm => Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', heq⟩ := hx'
      have e0 := (hWs _ _ z hz.1).2.1
      have e0' := (hWs _ _ z' hz'.1).2.1
      have hq0 : ΦY m (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = ΦY m' (Fin.cons (z' 0) (Fin.tail (Fin.tail z'))) := by
        have := congrArg (q 0) heq
        rw [show q 0 (ΦW m z) = _ from e0, show q 0 (ΦW m' z') = _ from e0'] at this
        exact this.symm
      refine Set.disjoint_left.1 (hdisY m m' hm) ⟨_, ?_, rfl⟩ ⟨_, ?_, hq0.symm⟩
      · show Fin.tail (Fin.cons (z 0) (Fin.tail (Fin.tail z)) : Fin (d + 1) → ℂ) ∈ B m
        rw [Fin.tail_cons]; exact hz
      · show Fin.tail (Fin.cons (z' 0) (Fin.tail (Fin.tail z')) : Fin (d + 1) → ℂ) ∈ B m'
        rw [Fin.tail_cons]; exact hz'
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  · refine hnull_mono _ ?_ (hnull_un _ _ (GlobalTheory.T.flag_adjacent_twisted_resolution_seventh K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb RW q hq h0 h1 hinj))
    intro x hx
    obtain ⟨m, hm⟩ := hpc_cov (FA.pr (q 0 x))
    refine Set.mem_iUnion.2 ⟨(tm m).2, hm.1.2, ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, a₀, a₁, ho⟩ := GlobalTheory.T.flag_adjacent_twisted_resolution_fourth K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb RW q hq h0 h1 hinj
      (tm m).2 x hm.1.2 (fun p => (hcon.2 p).1) (fun p => (hcon.2 p).2)
    have hbs := hm.1.1
    let w := mk ((BM.Rb.A.chart (tm m).1) (FA.pr (q 0 x))) c
    have hbw : bpt (tm m).1 w = FA.pr (q 0 x) := by
      show (BM.Rb.A.chart (tm m).1).symm (base w) = _
      rw [base_mk]; exact (BM.Rb.A.chart (tm m).1).left_inv hbs
    have hwU : w ∈ U m := ⟨by
      show base w ∈ _
      rw [base_mk]; exact (BM.Rb.A.chart (tm m).1).map_source hbs, by
      show bpt (tm m).1 w ∈ _
      rw [hbw]; exact ⟨hm.1.2, hcon.1⟩⟩
    let z : Fin (d + 2) → ℂ := Fin.cons a₀ (Fin.cons a₁ w)
    have hzt : Fin.tail (Fin.tail z) = w := by
      show Fin.tail (Fin.tail (Fin.cons a₀ (Fin.cons a₁ w) : Fin (d + 2) → ℂ)) = w
      rw [Fin.tail_cons, Fin.tail_cons]
    have hz0 : z 0 = a₀ := rfl
    have hz1 : z 1 = a₁ := rfl
    have hz : Fin.tail (Fin.tail z) ∈ U m := by rw [hzt]; exact hwU
    have o := (hWs _ _ z hz).1
    rw [hzt, hz0, hz1] at o
    have o' : SameOrbit (RW.lift (ΦW m z) (ΦW m z)) (FC.wVec M (BM.F (tm m).2) (FC.bvec BM (tm m).2 (bpt (tm m).1 w))
      (FC.Lca τ ca cb (cc w) a₀) τ a k₀ ca cb (a₁ - a₀)) := o
    rw [hbw, cc_mk] at o'
    have e1 : ΦW m z = x := hWinj _ _ (orbit_trans o' (orbit_symm ho))
    refine hx (Set.mem_iUnion.2 ⟨m, z, ?_, e1⟩)
    show Fin.tail (Fin.tail z) ∈ B m
    rw [hzt]
    refine ⟨hwU, ?_⟩
    show bpt (tm m).1 w ∈ pc m
    rw [hbw]; exact hm
  · intro m z hz hmem
    have h2 : FA.S.s (ΦY m z) (ΦY m z) = 0 := hmem
    rw [FA.s_eq] at h2
    have h3 : FA.pr (ΦY m z) ∈ bdry BM.s := h2
    have e1 : FA.pr (ΦY m z) = bpt (tm m).1 (Fin.tail z) := (hYs _ _ z hz).1
    rw [e1] at h3
    exact hz.2.2 h3
  · intro m
    refine ⟨(tm m).2, Hh, bpt (tm m).1,
      fun τ' r s w _ => AnalyticAt.comp (g := fun c => FC.Lc τ ca cb c τ' r s) (f := cc) (lc2 τ' r s _ trivial) (cc_an w trivial),
      hbpc _ _, hbpa _ _, fun w hw => ⟨hw.2, fun τ' => lc1 _ τ'⟩, fun w _ r s => rfl, fun z hz x₀ hx₀ => ?_,
      fun z hz => (hWs _ _ z hz).2⟩
    obtain ⟨hg1, hg2, hg3, hg4⟩ := hgood (tm m).2 _ hz.2.1
    refine ⟨_, (hYs _ _ z hz).2 x₀ hx₀, ?_, fun τ' i => ?_⟩
    · rw [FC.basePart_flagPt]; exact hg4
    · have := FC.exactAt_flagPt M (BM.F (tm m).2) hg3
        (Function.update (fun τ' => Hh τ' (Fin.tail z)) τ (Hh τ (Fin.tail z) * (1 + Matrix.single cb ca (z 0)))) (τ', i)
      rw [Function.update_apply] at this
      exact this
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
end
end
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.flag_adjacent_rows_dimension : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∃ (U B : ℕ → Set (Fin d → ℂ)) (G : ℕ → (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (ΦY : ℕ → (Fin (d + 1) → ℂ) → FA.S.X) (ΦW : ℕ → (Fin (d + 2) → ℂ) → RW.X), (∀ m, IsOpen (U m)) ∧ (∀ m, MeasurableSet (B m) ∧ B m ⊆ U m) ∧ IsParamCover FA.S.A (fun m => {z | Fin.tail z ∈ U m}) (fun m => {z | Fin.tail z ∈ B m}) ΦY ∧ IsParamCover RW.A (fun m => {z | Fin.tail (Fin.tail z) ∈ U m}) (fun m => {z | Fin.tail (Fin.tail z) ∈ B m}) ΦW ∧ (∀ m (z : Fin (d + 1) → ℂ), Fin.tail z ∈ U m → ΦY m z ∉ bdry FA.S.s) ∧ ∀ m, IsFibreChart FA τ a ca cb q (U m) (G m) (ΦY m) (ΦW m) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.fibre_charts | exact GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.fibre_charts | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.fibre_charts <;> assumption)
end
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq
theorem ansq_exists : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → ∃ (Q : AnSq (FA.S.comap some) (τ, a) (xiCoef τ a)) (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (e : RW.X → Q.SW.X), HoloMap RW.A Q.SW.A e ∧ IsDegreeOff Q.SW.A RW.A e 1 ∅ ∧ (∀ x x₀, FA.Re.π x₀ = Q.q 0 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) fun p => RW.lift x x ⟨some p.1, p.2⟩) ∧ (∀ x x₀, FA.Re.π x₀ = Q.q 1 (e x) → ∃ z₁, SameOrbit (FA.Re.R.lift x₀ x₀) z₁ ∧ (∀ p : (Σ k, ι k), p.1 ≠ k₀ → z₁ p = RW.lift x x ⟨some p.1, p.2⟩) ∧ ∀ m : ι k₀, z₁ ⟨k₀, m⟩ = RW.lift x x ⟨none, m⟩) ∧ (Function.Injective fun w => (Q.q 0 w, Q.q 1 w)) ∧ ∀ x (z₀ z₁ : (Σ k, ι k) → ℂ) F (h : Matrix (Fin N) (Fin N) ℂ) (t : ℂ), M.IsFrame F → M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) → (∀ x₀, FA.Re.π x₀ = Q.q 0 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) z₀) → (∀ x₀, FA.Re.π x₀ = Q.q 1 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) z₁) → IsBlockDiag j h → h.det ≠ 0 → t ≠ 0 → (∀ i, M.ExactAt F (τ, i) z₀ h) → (∀ i, M.ExactAt F (τ, i) z₁ (h * (1 + Matrix.single cb ca t))) → logNormSec Q.L' Q.v (e x) + Q.cst = Real.log ‖t * ∏ i : Fin N, (if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) (basePart M.blk z₀) * (if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1) else minorIJ h (omIdx N j) (omIdx N j))) ^ xiCoef τ a (τ, i)‖ + (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((fsHerm ι (M.dy p)).h z₀) + Real.log ((fsHerm ι (M.dy p)).h z₁)) := by
  intro hin K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb har
  have hdim := GlobalTheory.T.flag_analytic_dimension_count K ι Φ y Ψ N j M n d BM FA
  obtain ⟨RW, pr, hpr, hbase, hch⟩ := GlobalTheory.T.flag_adjacent_rows_resolution K ι Φ y Ψ N j M n d BM.Rb τ a b k₀ ca cb hb hs hk hca hcb har hdim
  obtain ⟨q, hq, hpq, hl0, hl1, hinj, hbp⟩ :=
    GlobalTheory.T.flag_adjacent_rows_analytic K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb har RW pr hpr hbase
  have hch' : ∀ x, ∃ (ψ : OpenPartialHomeomorph RW.X (Fin (d + 2) → ℂ)) (kb : Fin BM.Rb.A.n) (σ : Fin n ↪ Fin (d + 2)),
      IsCompatChart RW.A ψ ∧ x ∈ ψ.source ∧ (∀ x' ∈ ψ.source, pr x' ∈ (BM.Rb.A.chart kb).source ∧
        ∀ i, BM.Rb.A.chart kb (pr x') i = ψ x' (σ i)) := fun x => by
    obtain ⟨ψ, kb, σ, i₀, F, H, hx, h1, -, -, h4, -⟩ := hch x
    exact ⟨ψ, kb, σ, h1, hx, h4⟩
  obtain ⟨pL, sL, nL, -⟩ := GlobalTheory.T.snc_adapted_atlas_projection (d + 2) n RW.X BM.Rb.X RW.A BM.Rb.A BM.Bat pr hpr BM.L BM.s BM.nb BM.m BM.W
    BM.potL BM.sec BM.snc BM.norm_le hch'
  obtain ⟨hA, hfs, hΘ⟩ := GlobalTheory.T.log_resolution_fubini_study_positive (Option K) (fun o => ι (o.getD k₀)) _ (d + 2) RW
  have hL : ∀ i, (FA.S.comap some).L.pullback (q i) (hq i).1 = BM.L.pullback pr hpr.1 := fun i => by
    show FA.S.L.pullback (q i) (hq i).1 = _
    have e := FA.L_eq
    revert e
    generalize FA.S.L = LL
    intro e
    subst e
    exact pullback_pullback _ _ _ _ _ _ _ (hpq i)
  have hs' : ∀ i, (fun x y => (FA.S.comap some).s (q i x) (q i y)) = fun x y => BM.s (pr x) (pr y) := fun i => by
    funext x y
    show FA.S.s (q i x) (q i y) = _
    rw [FA.s_eq]
    show BM.s ((FA.pr ∘ q i) x) ((FA.pr ∘ q i) y) = _
    rw [hpq i]
  obtain ⟨C₅, C, t₀, ht₀, hmem⟩ := GlobalTheory.T.two_map_pullback_energy (d + 1) (d + 2) (Ψ × Fin N) (FA.S.comap some) RW.X RW.A
    (potOf RW (fsHerm _ fun _ => 1)) (BM.L.pullback pr hpr.1) (fun x y => BM.s (pr x) (pr y)) BM.nb BM.m
    (fun k => pr ⁻¹' BM.W k) q hq hin.pullback (hA _ hfs) hΘ pL sL nL (fun x => BM.norm_le (pr x)) hL hs'
  obtain ⟨L', v, Dg, cst, potL', secv, sncv, sncsv, normv, hN⟩ :=
    GlobalTheory.T.flag_adjacent_rows_base_metric K ι Φ y Ψ N j M n d BM τ a b k₀ ca cb hb hs hk hca hcb har RW pr hpr.1 ⟨hpr, hbase, hch⟩
  obtain ⟨U, B, G, ΦY, ΦW, U_open, B_meas, coverY, coverW, ΦY_open, hfc⟩ :=
    GlobalTheory.T.flag_adjacent_rows_dimension K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb hdim RW q hq hl0 hl1 hinj
  obtain ⟨α, G_pos, G_smooth, α_smooth, xi_pot, base_pot, norm_hom⟩ :=
    GlobalTheory.T.flag_adjacent_rows_log_resolution K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hs hk hca hcb RW q hq hl0 hl1 L' v cst hN U G ΦY ΦW U_open hfc
  let SW : AnSys (d + 2) (Option (Ψ × Fin N)) :=
    { X := RW.X
      A := RW.A
      Θ := potOf RW (fsHerm _ fun _ => 1)
      L := BM.L.pullback pr hpr.1
      s := fun x y => BM.s (pr x) (pr y)
      nb := BM.nb
      m := BM.m
      W := fun k => pr ⁻¹' BM.W k
      potΘ := hA _ hfs
      posΘ := hΘ
      potL := pL
      sec := sL
      snc := nL
      norm_le := fun x => BM.norm_le (pr x)
      th := fun o => o.elim (((FA.S.comap some).th (τ, a)).pullback (q 1) (hq 1).1)
        fun p => ((FA.S.comap some).th p).pullback (q 0) (hq 0).1
      ph := fun o => o.elim ((FA.S.comap some).ph (τ, a) ∘ q 1) fun p => (FA.S.comap some).ph p ∘ q 0
      phT := fun o => o.elim (fun t => (FA.S.comap some).phT (τ, a) t ∘ q 1)
        fun p t => (FA.S.comap some).phT p t ∘ q 0
      C₅ := C₅
      C := C
      t₀ := t₀
      sing := fun o => by
        cases o with
        | none => exact (hmem 1 (τ, a)).1
        | some p => exact (hmem 0 p).1
      reg := fun o => by
        cases o with
        | none => exact (hmem 1 (τ, a)).2.1
        | some p => exact (hmem 0 p).2.1
      c2 := fun o => by
        cases o with
        | none => exact (hmem 1 (τ, a)).2.2
        | some p => exact (hmem 0 p).2.2 }
  have hsame : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X), SamePot A Set.univ P P :=
    fun A P x _ => ⟨Set.univ, isOpen_univ, trivial, fun _ => 0, fun _ _ _ => analyticAt_const, fun y _ => by simp⟩
  let Q : AnSq (FA.S.comap some) (τ, a) (xiCoef τ a) :=
    { eps_a₀ := by simp [xiCoef]
      SW := SW
      q := q
      holo := hq
      bdry_eq := fun i => by
        ext x
        show BM.s (pr x) (pr x) ≠ 0 ↔ FA.S.s (q i x) (q i x) ≠ 0
        rw [FA.s_eq]
        show _ ↔ BM.s ((FA.pr ∘ q i) x) ((FA.pr ∘ q i) x) ≠ 0
        rw [hpq i]
      t₀_le := ht₀
      th0 := fun p => hsame _ _
      th1 := hsame _ _
      ph0 := fun _ => rfl
      ph1 := rfl
      phase_some_eq_comp_first_projection := fun _ _ => rfl
      phase_none_eq_comp_second_projection := fun _ => rfl
      base_ph := fun p hp => (hbp p hp).1
      base_phT := fun p hp t => (hbp p hp).2 t
      L' := L'
      v := v
      Dg := Dg
      cst := cst
      potL' := potL'
      secv := secv
      sncv := sncv
      sncsv := sncsv
      normv := normv
      U := U
      B := B
      G := G
      α := α
      ΦY := ΦY
      ΦW := ΦW
      U_open := U_open
      B_meas := B_meas
      G_pos := G_pos
      G_smooth := G_smooth
      α_smooth := fun m p => α_smooth m p
      coverY := coverY
      coverW := coverW
      ΦY_open := ΦY_open
      first_projection_chart_compat := fun m z hz => by
        obtain ⟨l, H, bp, -, -, -, -, -, -, h⟩ := hfc m
        exact (h z hz).1
      second_projection_chart_compat := fun m z hz => by
        obtain ⟨l, H, bp, -, -, -, -, -, -, h⟩ := hfc m
        exact (h z hz).2
      xi_pot := xi_pot
      base_pot := base_pot
      norm_hom := norm_hom }
  have hsurj : ∀ w, ∃ x₀, FA.Re.π x₀ = w := fun w => by
    have hd := FA.Re.degree
    rw [FA.deg_one, FA.br_empty] at hd
    obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.1 (hd.2.2.2.2.1 w (Set.notMem_empty w))
    exact ⟨x₀, (hx₀ ▸ Set.mem_singleton x₀ : x₀ ∈ FA.Re.π ⁻¹' {w})⟩
  refine ⟨Q, RW, id, ⟨continuous_id, fun j k => RW.A.holo j k⟩, isDegreeOff_id RW.A, hl0, ?_, hinj, ?_⟩
  · intro x x₀ hx
    refine ⟨sndPt k₀ (RW.lift x x), hl1 x x₀ hx, fun p hp => ?_, fun m => ?_⟩
    · show RW.lift x x (v₁ k₀ p) = _
      rw [v₁_ne hp]
    · show RW.lift x x (v₁ k₀ ⟨k₀, m⟩) = _
      rw [v₁_self]
  · intro x z₀ z₁ F h t hF hG h0 h1 hh hd ht hE0 hE1
    obtain ⟨x₀, hx₀⟩ := hsurj (q 0 x)
    obtain ⟨x₁, hx₁⟩ := hsurj (q 1 x)
    exact hN x z₀ z₁ F h t hF hG (orbit_trans (orbit_symm (h0 x₀ hx₀)) (hl0 x x₀ hx₀)) (orbit_trans (orbit_symm (h1 x₁ hx₁)) (hl1 x x₁ hx₁))
      hh hd ht hE0 hE1
end GlobalTheory.CompanionTheory.Ar.PB.WSq
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000
theorem solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → ∃ (Q : AnSq (FA.S.comap some) (τ, a) (xiCoef τ a)) (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (e : RW.X → Q.SW.X), HoloMap RW.A Q.SW.A e ∧ IsDegreeOff Q.SW.A RW.A e 1 ∅ ∧ (∀ x x₀, FA.Re.π x₀ = Q.q 0 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) fun p => RW.lift x x ⟨some p.1, p.2⟩) ∧ (∀ x x₀, FA.Re.π x₀ = Q.q 1 (e x) → ∃ z₁, SameOrbit (FA.Re.R.lift x₀ x₀) z₁ ∧ (∀ p : (Σ k, ι k), p.1 ≠ k₀ → z₁ p = RW.lift x x ⟨some p.1, p.2⟩) ∧ ∀ m : ι k₀, z₁ ⟨k₀, m⟩ = RW.lift x x ⟨none, m⟩) ∧ (Function.Injective fun w => (Q.q 0 w, Q.q 1 w)) ∧ ∀ x (z₀ z₁ : (Σ k, ι k) → ℂ) F (h : Matrix (Fin N) (Fin N) ℂ) (t : ℂ), M.IsFrame F → M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) → (∀ x₀, FA.Re.π x₀ = Q.q 0 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) z₀) → (∀ x₀, FA.Re.π x₀ = Q.q 1 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) z₁) → IsBlockDiag j h → h.det ≠ 0 → t ≠ 0 → (∀ i, M.ExactAt F (τ, i) z₀ h) → (∀ i, M.ExactAt F (τ, i) z₁ (h * (1 + Matrix.single cb ca t))) → logNormSec Q.L' Q.v (e x) + Q.cst = Real.log ‖t * ∏ i : Fin N, (if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) (basePart M.blk z₀) * (if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1) else minorIJ h (omIdx N j) (omIdx N j))) ^ xiCoef τ a (τ, i)‖ + (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((fsHerm ι (M.dy p)).h z₀) + Real.log ((fsHerm ι (M.dy p)).h z₁)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WSq.ansq_exists | exact GlobalTheory.CompanionTheory.Ar.PB.WSq.ansq_exists | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WSq.ansq_exists <;> assumption)
