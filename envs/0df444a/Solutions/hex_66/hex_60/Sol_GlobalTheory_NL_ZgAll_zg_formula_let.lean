-- Prove2me | solution 1 for GlobalTheory.NL.ZgAll.zg_formula_let
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:43:42.451142+00:00
-- url     : https://prove2.me/submissions/474a09e7-89f0-4c5f-9687-9a050e8d5fbb

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiWachLatticeClosedWeakStatement
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormula
import Theorems.hex_bf.hex_79.Thm_GlobalTheory_HWL_Coord_exists_gamma_coordinates
import Theorems.hex_83.hex_c2.Thm_GlobalTheory_HerrClassMaps_TWact_mul
import Theorems.hex_4f.hex_e2.Thm_GlobalTheory_HerrClassMaps_TWact_one_tmul
import Theorems.hex_b3.hex_c6.Thm_GlobalTheory_HerrClassMaps_compact_GK
import Theorems.hex_12.hex_5c.Thm_GlobalTheory_HerrClassMaps_gRW_mul
import Theorems.hex_5b.hex_ce.Thm_GlobalTheory_NL_ZgAll_mem_and_comm
import Theorems.hex_9a.hex_28.Thm_GlobalTheory_NL_ZgAll_uniq
import Theorems.hex_17.hex_50.Thm_GlobalTheory_T_etaleComparison_pi_wachLattice_closed_weak
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 8000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ZgAll
set_option maxHeartbeats 8000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (y z : W.DD T), z ∈ aN W T letπ → ∀ hyz : (y, z) ∈ W.divisibleCocycles T, ∃ zz : ↥W.GKs → W.DD T, (∀ g, zz g ∈ aN W T letπ) ∧ (∀ g, W.γ T (zz g) - zz g = W.γD T (W.resΓ g) z - z) ∧ ∀ b : TW (RW LL) T, TWmap (φRW LL) T b - b = E.jD T y → ∃ c : ↥(latticeCocycles (resLat T W.GKs)), Submodule.Quotient.mk c = W.cl T ⟨(y, z), hyz⟩ ∧ ∀ g : ↥W.GKs, ∃ t : ↥T.L.T, (t : T.V) = (c : ↥W.GKs → T.V) g ∧ (1 : RW LL) ⊗ₜ[↥(OL LL)] t = E.jD T (zz g) - (TWact ((D.locA l).gRW LL ((g : ↥(GK K)) : GQ l)) T g b - b) := by
  intro D HW F l _ K s LL h W E T hT y z hz hyz
  have hc := GlobalTheory.HerrClassMaps.compact_GK K
  have H2 := GlobalTheory.HWL.Coord.exists_gamma_coordinates l (D.loc l) K s LL h (gamOf W ((HW l).W_s K s LL h))
  rcases H2 with ⟨⟨lam₀, hlc₀, hl1₀, hlg₀, ⟨g₁, hg₁⟩, hcl⟩, -⟩
  have hcs : CompactSpace ↥W.GKs := isCompact_iff_compactSpace.1 hcl.isCompact
  have hlamW : ∃ lam : ↥W.GKs →* Multiplicative ℤ_[l], Continuous lam ∧
      (∀ g : ↥W.GKs, lam g = 1 ↔ W.resΓ (g : ↥(GK K)) = 1) ∧
      (∀ g : ↥W.GKs, lam g = Multiplicative.ofAdd 1 ↔ W.resΓ (g : ↥(GK K)) = W.gam) ∧
      ∃ g : ↥W.GKs, lam g = Multiplicative.ofAdd 1 := ⟨lam₀, hlc₀, hl1₀, hlg₀, g₁, hg₁⟩
  rcases hlamW with ⟨lam, hlc, hl1, hlg, g₀, hg₀⟩
  have H1 := GlobalTheory.T.etaleComparison_pi_wachLattice_closed_weak D HW F l K s LL h T hT
  rcases H1 with ⟨τ, hT2, hTG, hact, hemb, hclo⟩

  let a : ↥W.GKs → TW (RW LL) T →+ TW (RW LL) T := fun g =>
    (TWact ((D.locA l).gRW LL (((g : ↥(GK K))) : GQ l)) T (g : ↥(GK K))).toAddMonoidHom
  have ha1 : ∀ g x, a g x = TWact ((D.locA l).gRW LL (((g : ↥(GK K))) : GQ l)) T (g : ↥(GK K)) x :=
    fun g x => rfl
  have hamul : ∀ g g' x, a (g * g') x = a g (a g' x) := by
    intro g g' x
    simp only [ha1]
    exact GlobalTheory.HerrClassMaps.TWact_mul _ _ _
      (fun r => GlobalTheory.HerrClassMaps.gRW_mul (D.locA l) LL _ _ r) T _ _ x
  have ha1t : ∀ g (t : ↥T.L.T), a g ((1 : RW LL) ⊗ₜ[↥(OL LL)] t) =
      (1 : RW LL) ⊗ₜ[↥(OL LL)] (⟨T.ρ (g : ↥(GK K)) t, T.L.stable _ t t.2⟩ : ↥T.L.T) := fun g t =>
    GlobalTheory.HerrClassMaps.TWact_one_tmul _ T _ t
  have haj : ∀ g (w : W.DD T), a g (E.jD T w) = E.jD T (W.γD T (W.resΓ (g : ↥(GK K))) w) := fun g w =>
    (E.jD_act T (g : ↥(GK K)) w).symm
  letI := τ
  have hl1' := hl1
  have hlg' := hlg
  have hstab : ∀ (γ' : W.Gam) (w : W.DD T), w ∈ aN W T letπ → W.γD T γ' w ∈ aN W T letπ := by
    intro γ' w hw
    obtain ⟨n, hn, rfl⟩ := hw
    have hx : (letπ : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) • n ∈ W.N T := (W.N T).smul_mem _ hn
    obtain ⟨y', hy', e⟩ := W.N_π T γ' _ hx
    refine ⟨n + y', (W.N T).add_mem hn hy', ?_⟩
    change (letπ : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) • (n + y') =
      W.γD T γ' ((letπ : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) • n)
    rw [smul_add, ← e]
    abel
  let J : AddSubgroup (TW (RW LL) T) :=
    (aN W T letπ).toAddSubgroup.map (E.jD T).toAddMonoidHom
  have hJm : ∀ x, x ∈ J ↔ ∃ w ∈ aN W T letπ, E.jD T w = x := fun x => AddSubgroup.mem_map
  have hJ : IsClosed (J : Set (TW (RW LL) T)) := by
    have : (J : Set (TW (RW LL) T)) = E.jD T '' (aN W T letπ : Set (W.DD T)) := by
      ext x
      exact (hJm x).trans Iff.rfl
    rw [this]; exact hclo
  have hJa : ∀ g, ∀ x ∈ J, a g x ∈ J := by
    intro g x hx
    obtain ⟨w, hw, rfl⟩ := (hJm x).1 hx
    rw [haj]
    exact (hJm _).2 ⟨_, hstab _ w hw, rfl⟩
  have hJk : ∀ h' : ↥W.GKs, lam h' = 1 → ∀ x ∈ J, a h' x = x := by
    intro h' hh x hx
    obtain ⟨w, -, rfl⟩ := (hJm x).1 hx
    rw [haj, (hl1' h').1 hh, W.γD_one]
  haveI hCA : ContinuousAdd (TW (RW LL) T) := hTG.toContinuousAdd
  haveI hCN : ContinuousNeg (TW (RW LL) T) := hTG.toContinuousNeg
  haveI hCS : ContinuousSub (TW (RW LL) T) :=
    ⟨Continuous.congr (continuous_fst.add continuous_snd.neg) (fun p => (sub_eq_add_neg p.1 p.2).symm)⟩
  let Zf : TW (RW LL) T → ↥(latticeCocycles (resLat T W.GKs)) → ↥W.GKs → TW (RW LL) T := fun b c g =>
    (1 : RW LL) ⊗ₜ[↥(OL LL)] (⟨(c : ↥W.GKs → T.V) g, GlobalTheory.HerrClassMaps.mem_T c g⟩ : ↥T.L.T) + (a g b - b)
  have hZc : ∀ b c, Continuous (Zf b c) := fun b c =>
    (hemb.comp (c.2.1.1.subtype_mk fun g => GlobalTheory.HerrClassMaps.mem_T c g)).add
      (((hact b).comp continuous_subtype_val).sub continuous_const)
  have hZm : ∀ b c g g', Zf b c (g * g') = Zf b c g + a g (Zf b c g') := by
    intro b c g g'
    have e : (⟨(c : ↥W.GKs → T.V) (g * g'), GlobalTheory.HerrClassMaps.mem_T c (g * g')⟩ : ↥T.L.T) =
        ⟨(c : ↥W.GKs → T.V) g, GlobalTheory.HerrClassMaps.mem_T c g⟩ +
          ⟨T.ρ (g : ↥(GK K)) ((c : ↥W.GKs → T.V) g'), T.L.stable _ _ (GlobalTheory.HerrClassMaps.mem_T c g')⟩ :=
      Subtype.ext (c.2.1.2 g g')
    simp only [Zf, map_add, map_sub, ha1t, hamul, e, TensorProduct.tmul_add]
    abel
  have hfit : ∀ b, TWmap (φRW LL) T b - b = E.jD T y → ∃ c : ↥(latticeCocycles (resLat T W.GKs)),
      Submodule.Quotient.mk c = W.cl T ⟨(y, z), hyz⟩ ∧ (∀ h' : ↥W.GKs, lam h' = 1 → Zf b c h' = 0) ∧
        Zf b c g₀ = E.jD T z := by
    intro b hb
    have H := E.cl_def T ⟨(y, z), hyz⟩ b hb
    rcases H with ⟨c, hc1, hc2⟩
    refine ⟨c, hc1, fun h' hh => ?_, ?_⟩
    · have e := (hc2 h' ⟨_, GlobalTheory.HerrClassMaps.mem_T c h'⟩ rfl).1 ((hl1' h').1 hh)
      simp only [Zf]
      rw [e]
      exact neg_add_cancel _
    · have e := (hc2 g₀ ⟨_, GlobalTheory.HerrClassMaps.mem_T c g₀⟩ rfl).2 ((hlg' g₀).1 hg₀)
      simp only [Zf]
      simp only [e]
      exact sub_add_cancel _ _
  have hb₀ex := (GlobalTheory.WittTensorFixed.main l K LL T).1 (E.jD T y)
  rcases hb₀ex with ⟨b₀, hb₀⟩
  have H0 := hfit b₀ hb₀
  rcases H0 with ⟨c₀, -, hk₀, hg₀'⟩
  have hzJ : E.jD T z ∈ J := (hJm _).2 ⟨z, hz, rfl⟩
  have HM := mem_and_comm a lam hlc g₀ hg₀ J hJ hJa hJk _ hzJ (Zf b₀ c₀) (hZc b₀ c₀) (hZm b₀ c₀) hk₀ hg₀'
  rcases HM with ⟨hall, hcomm⟩
  choose zz hzz hzzj using fun g => (hJm _).1 (hall g)
  refine ⟨zz, hzz, fun g => ?_, fun b hb => ?_⟩
  · apply E.jD_inj T
    have h1 := hcomm g
    simp only [← hzzj g, haj, (hlg' g₀).1 hg₀] at h1
    simp only [map_sub, LocWach.γ]
    exact h1
  · have H := hfit b hb
    rcases H with ⟨c, hc1, hk, hgc⟩
    refine ⟨c, hc1, fun g => ⟨⟨_, GlobalTheory.HerrClassMaps.mem_T c g⟩, rfl, ?_⟩⟩
    have hu := uniq a lam hlc g₀ hg₀ (Zf b c) (Zf b₀ c₀) (hZc b c) (hZc b₀ c₀) (hZm b c) (hZm b₀ c₀) hk hk₀
      (hgc.trans hg₀'.symm) g
    simp only [hzzj g, ← hu]
    simp only [Zf]
    exact (add_sub_cancel_right _ _).symm
