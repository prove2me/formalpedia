-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.mapsTo_twoFlagFramesOrthogonal_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:26:19.432522+00:00
-- url     : https://prove2.me/submissions/b6e71f58-758c-41ac-8c1e-6e1c5b180244

import Mathlib
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_5d.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_holoMap_comp
import Theorems.hex_56.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_isMultiHomog_mul
import Theorems.hex_9c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_basePart_snd
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_T_flag_cover_arithmetic_eighth
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_T_flag_cover_arithmetic_fifth
import Theorems.hex_72.hex_d7.Thm_GlobalTheory_T_flag_cover_arithmetic_fourth
import Theorems.hex_91.hex_de.Thm_GlobalTheory_T_flag_cover_arithmetic_seventh
import Theorems.hex_f7.hex_36.Thm_GlobalTheory_T_flag_cover_arithmetic_sixth
import Theorems.hex_eb.hex_cb.Thm_GlobalTheory_T_flag_cover_arithmetic_third
import Theorems.hex_a3.hex_32.Thm_GlobalTheory_T_log_resolution_compatible_pullback
import Theorems.hex_e4.hex_19.Thm_GlobalTheory_T_log_resolution_map_locally_analytic
import Theorems.hex_26.hex_82.Thm_PositivityTheory_Xgp_c_sqsys_RelW_orbit
import Theorems.hex_85.hex_3e.Thm_PositivityTheory_Xgp_c_sqsys_Sw_arith
import Theorems.hex_90.hex_66.Thm_PositivityTheory_Xgp_c_sqsys_Sw_snd_mem
import Theorems.hex_e9.hex_86.Thm_PositivityTheory_Xgp_c_sqsys_analytic_comp_idx
import Theorems.hex_60.hex_5d.Thm_PositivityTheory_Xgp_c_sqsys_analytic_join
import Theorems.hex_59.hex_5a.Thm_PositivityTheory_Xgp_c_sqsys_continuous_comp_idx
import Theorems.hex_d9.hex_ed.Thm_PositivityTheory_Xgp_c_sqsys_exists_homog_eval_eq_zero_of_relW
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_Xgp_c_sqsys_fst_mem
import Theorems.hex_c3.hex_22.Thm_PositivityTheory_Xgp_c_sqsys_join_orbit
import Theorems.hex_5b.hex_05.Thm_PositivityTheory_Xgp_c_sqsys_local_analytic_section_coords
import Theorems.hex_02.hex_70.Thm_PositivityTheory_Xgp_c_sqsys_ncard_orbits_relW_eq_ncard_orbits_isImg
import Theorems.hex_8e.hex_bc.Thm_PositivityTheory_Xgp_c_sqsys_pull_alt
import Theorems.hex_bd.hex_92.Thm_PositivityTheory_Xgp_c_sqsys_pull_form
import Theorems.hex_a1.hex_e6.Thm_PositivityTheory_Xgp_c_sqsys_sameOrbit_of_relW_relW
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {k₀' : K'} {ca cb : Fin N}
  {d : ℕ}
theorem solution (hRes : ResExistsStatement) (Cv : FlagCover M' M) (S : Sw M τ a b k₀ ca cb) (S' : Sw M' τ a b k₀' ca cb)
    (hy : IsArithVar (mCoordIdeal y) (d + 2)) (hy' : IsArithVar (mCoordIdeal y') (d + 2))
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas (d + 2) X)
    (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (e : RW.X → X)
    (he : HoloMap RW.A A e) (hdeg : IsDegreeOff A RW.A e 1 ∅) :
    ∃ (J : Ideal (MRing fun o : Option K' => ι' (o.getD k₀')))
      (R' : AnLogRes (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)) J (d + 2)) (g : R'.X → RW.X) (br : Set X),
      HoloMap R'.A RW.A g ∧ IsDegreeOff A R'.A (e ∘ g) Cv.deg br ∧
        ∀ x, RelW Cv k₀ k₀' (R'.lift x x) (RW.lift (g x) (g x)) := by
  have hP := S.arith hy
  have hP' := S'.arith hy'
  have heinj : Function.Injective e := by
    intro u v huv
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (hdeg.2.2.2.2.1 (e u) (by simp))
    have hu : u ∈ e ⁻¹' {e u} := rfl
    have hv : v ∈ e ⁻¹' {e u} := huv.symm
    rw [hc] at hu hv
    exact hu.trans hv.symm
  have hnot : ∀ z : (Σ o : Option K, ι (o.getD k₀)) → ℂ, z ∉ mcPts ⊤ := by
    intro z h
    have := h.2 1 trivial
    simp at this
  have htop : IsMultiHomogIdeal (⊤ : Ideal (MRing fun o : Option K' => ι' (o.getD k₀'))) := by
    refine ⟨{1}, fun f hf => ⟨0, ?_⟩, by simp⟩
    rw [Set.mem_singleton_iff.mp hf]
    intro m hm k
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
    simp [hm]
  obtain ⟨J', -, hJ'h, hJ'n, ⟨R'⟩⟩ := hRes _ _ _ ⊤ (d + 2) hP' htop fun h => hP'.2.1.1.ne_top (top_le_iff.mp h)
  have hmem' : ∀ x, R'.lift x x ∈ mcPts _ := fun x => R'.mem x x (R'.mem_U x)
  have hmem : ∀ x, RW.lift x x ∈ mcPts _ := fun x => RW.mem x x (RW.mem_U x)
  have himg : ∀ x, ∃ x₀, RelW Cv k₀ k₀' (R'.lift x x) (RW.lift x₀ x₀) := by
    intro x
    obtain ⟨V, f, -, hzV, -, hf⟩ := local_analytic_section_coords Cv S S' hy' (hmem' x)
    obtain ⟨h1, h2⟩ := hf _ ⟨hzV, hmem' x⟩
    obtain ⟨x₀, hx⟩ := RW.surj _ h1 (hnot _)
    exact ⟨x₀, h2.orbit (Cj.sameOrbit_refl _) hx⟩
  choose g hg using himg
  have hgholo : HoloMap R'.A RW.A g := by
    refine GlobalTheory.T.log_resolution_map_locally_analytic _ _ _ _ _ ⊤ _ J' (d + 2) (d + 2) RW R' g rfl fun x => ?_
    obtain ⟨V, f, hV, hzV, hf, hff⟩ := local_analytic_section_coords Cv S S' hy' (hmem' x)
    refine ⟨V, f, hV, hzV, hf, fun z' hz' x' hx' => ?_⟩
    exact sameOrbit_of_relW_relW Cv S' hy hy' hz'.2 (hff z' hz').2 ((hg x').orbit hx' (Cj.sameOrbit_refl _))
  have hholo : HoloMap R'.A A (e ∘ g) := holoMap_comp hgholo he
  have hbase := GlobalTheory.T.flag_cover_arithmetic_third K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy'
  obtain ⟨D₁, a₁, hD₁, hD₁n, hcount⟩ := GlobalTheory.T.flag_cover_arithmetic_fourth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy'
  obtain ⟨E₁, b₁, hE₁, hE₁n, hE₁e⟩ := GlobalTheory.T.flag_cover_arithmetic_sixth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' D₁ a₁ hD₁ hD₁n
  obtain ⟨G₁, c₁, hG₁, hG₁n, hG₁e⟩ := pull_form S hy hE₁ hE₁n
  obtain ⟨D₂, a₂, hD₂, hD₂n, het⟩ := GlobalTheory.T.flag_cover_arithmetic_seventh K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy'
  obtain ⟨E₂, b₂, hE₂, hE₂n, hE₂e⟩ := GlobalTheory.T.flag_cover_arithmetic_sixth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' D₂ a₂ hD₂ hD₂n
  obtain ⟨G₂, c₂, hG₂, hG₂n, hG₂e⟩ := pull_form S hy hE₂ hE₂n
  obtain ⟨G₃, c₃, hG₃, hG₃n, hG₃e⟩ := exists_homog_eval_eq_zero_of_relW Cv S S' hy hy' J' hJ'h hJ'n
  have hprime := hP.2.1.1
  have hGn : G₁ * G₂ * G₃ ∉ mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X) := fun h => by
    rcases hprime.mem_or_mem h with h | h
    · rcases hprime.mem_or_mem h with h | h
      · exact hG₁n h
      · exact hG₂n h
    · exact hG₃n h
  have hGh : IsMultiHomog (G₁ * G₂ * G₃) (c₁ + c₂ + c₃) :=
    CovMap.isMultiHomog_mul (CovMap.isMultiHomog_mul hG₁ hG₂) hG₃
  obtain ⟨G₄, c₄, hG₄, hG₄n, hG₄e⟩ := pull_alt Cv S S' hy hy' _ _ hGh hGn
  have hev : ∀ w : (Σ o : Option K, ι (o.getD k₀)) → ℂ, eval w (map (Int.castRingHom ℂ) (G₁ * G₂ * G₃)) ≠ 0 →
      eval w (map (Int.castRingHom ℂ) G₁) ≠ 0 ∧ eval w (map (Int.castRingHom ℂ) G₂) ≠ 0 := by
    intro w hw
    simp only [map_mul] at hw
    exact ⟨fun h => hw (by rw [h]; simp), fun h => hw (by rw [h]; simp)⟩
  refine ⟨J', R', g, _, hgholo, GlobalTheory.T.log_resolution_compatible_pullback _ _ _ _ _ ⊤ _ J' (d + 2) X A RW e R' _ (RelW Cv k₀ k₀')
    (G₁ * G₂ * G₃) G₄ _ c₄ Cv.deg rfl hP hP' he hdeg hholo hGh hGn hG₄ hG₄n
    (fun z z₁ w w₁ h h1 h2 => h.orbit h1 h2) ?_ ?_ ?_ ?_ (fun z hz w hw hi h0 => hG₄e z hz w hw hi h0) ?_, hg⟩
  · intro x x₀ h
    rw [heinj h]
    exact hg x
  · intro x x₀ h
    rw [RW.inj x₀ (g x) (hnot _) (sameOrbit_of_relW_relW Cv S' hy hy' (hmem' x) h (hg x))]
    rfl
  · intro w hw h0
    rw [ncard_orbits_relW_eq_ncard_orbits_isImg Cv S S' hy hy' hw, GlobalTheory.T.flag_cover_arithmetic_fifth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _ (fst_mem hw)]
    refine hcount _ (CPts.base_mem M (fst_mem hw)) ?_
    rw [← hE₁e, ← hG₁e]
    exact (hev w h0).1
  · intro z hz hzJ w hw hi
    have := hG₃e z hz hzJ w hw hi
    simp only [map_mul, this, mul_zero]
  · intro z hz w₀ hw₀ hi h0
    have hs := hbase _ (fst_mem hz) _ hi.1
    have h2 : eval (basePart M.blk (fstPt k₀ w₀)) (map (Int.castRingHom ℂ) D₂) ≠ 0 := by
      rw [← hE₂e, ← hG₂e]
      exact (hev w₀ h0).2
    obtain ⟨V, V', s, hV, hwV, hV', hbV, hs1, hs2⟩ := het _ (CPts.base_mem M' (fst_mem hz)) _ hs h2
    obtain ⟨U₀, U₀', f₀, hU₀, hw0, hU₀', hz0, hf₀, r₀⟩ := GlobalTheory.T.flag_cover_arithmetic_eighth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _
      (fst_mem hz) _ (fst_mem hw₀) hi.1 V V' s hV hwV hV' hbV hs1 hs2
    obtain ⟨U₁, U₁', f₁, hU₁, hw1, hU₁', hz1, hf₁, r₁⟩ := GlobalTheory.T.flag_cover_arithmetic_eighth K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _
      (S'.snd_mem hy' hz) _ (S.snd_mem hy hw₀) hi.2 V V' s hV (by rw [Pts.basePart_snd M S.hk]; exact hwV) hV'
      (by rw [Pts.basePart_snd M' S'.hk]; exact hbV) hs1 hs2
    refine ⟨fstPt k₀ ⁻¹' U₀ ∩ sndPt k₀ ⁻¹' U₁, fstPt k₀' ⁻¹' U₀' ∩ sndPt k₀' ⁻¹' U₁',
      fun u => joinPt k₀' (f₀ (fstPt k₀ u)) (f₁ (sndPt k₀ u)),
      (hU₀.preimage (continuous_comp_idx _)).inter (hU₁.preimage (continuous_comp_idx _)), ⟨hw0, hw1⟩,
      (hU₀'.preimage (continuous_comp_idx _)).inter (hU₁'.preimage (continuous_comp_idx _)), ⟨hz0, hz1⟩,
      fun u hu => analytic_join k₀' ((hf₀ _ hu.1).comp (analytic_comp_idx _ u))
        ((hf₁ _ hu.2).comp (analytic_comp_idx _ u)), fun z'' hz'' w hw hr => ?_⟩
    exact join_orbit (r₀ _ ⟨hz''.1.1, fst_mem hz''.2⟩ _ ⟨hw.1.1, fst_mem hw.2⟩ hr.1)
      (r₁ _ ⟨hz''.1.2, S'.snd_mem hy' hz''.2⟩ _ ⟨hw.1.2, S.snd_mem hy hw.2⟩ hr.2)
