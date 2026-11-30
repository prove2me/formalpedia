-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi.exists_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:49:37.894272+00:00
-- url     : https://prove2.me/submissions/16d3143f-1e94-47ea-856c-de2215deaa2c

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_b9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGeneric
import Theorems.hex_30.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_flag_coord
import Theorems.hex_77.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_clear_int
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_clear_span
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_unique
import Theorems.hex_a3.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_mul
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_exists
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_zero
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_one
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_reg_of_val
import Theorems.hex_2b.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_inv_nat_reg
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_76.hex_09.Thm_GlobalTheory_T_exists_graded_sandwich_coordinates
import Theorems.hex_99.hex_39.Thm_GlobalTheory_T_lattice_regular_at_local_point
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_T_lie_model_existsUnique_semilinear
import Theorems.hex_82.hex_9b.Thm_GlobalTheory_T_lie_model_isBaseChange
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (V : Lat ξ Li) (r : ℕ) (b₀ : Fin r → Li)
    (m : ℕ) (i : Fin r) (a : K → ℤ) (e₀ : Ω),
    CharZero Ω → (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → 0 < m →
    LinearIndependent Ω b₀ → Sandwich M V b₀ m → (V.gr b₀ i).IsDegOn Set.univ y a e₀ →
    ∀ (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ X),
      CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w → ∀ (B : HermitianBundle.{0} L) (MB : LieModel G z B.carrier)
      (F₀ F₁ : Submodule (𝓞 L) B.carrier), IsSubFibre M (flagStep Ω b₀ i) z MB F₀ →
      IsSubFibre M (flagStep Ω b₀ (i + 1)) z MB F₁ → ∀ c₀ : (k : K) → J k, (∀ k, w ⟨k, c₀ k⟩ ≠ 0) →
      ∃ φ : F₁ →ₗ[𝓞 L] L, (∀ x, φ x = 0 ↔ (x : B.carrier) ∈ F₀) ∧
        (∀ (x : F₁) (e : Li) (v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G) (t : Ω) (u : L),
          e ∈ flagStep Ω b₀ (i + 1) → M.ValAt _ e v → MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) (x : B.carrier) v →
          IsCls b₀ i e t → ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (t / gen y a e₀ c₀) u → φ x = u) := by
  intro X Ω _ ξ K _ J _ y G _ _ _ Li _ _ M V r b₀ m i a e₀ _hc hq hT hm hb₀ hS hD L _ _ w z hw B MB F₀ F₁ hF₀ hF₁ c₀ hc₀
  have hξ : IsCptGen ξ := hT.gen
  obtain ⟨zL, hzL⟩ : ∃ zL, zL = spMap (algebraMap (𝓞 L) L) ≫ z := ⟨_, rfl⟩
  rw [← hzL] at hw ⊢
  have hp : genPt ξ ⤳ centre zL := hq _
  have hIC : InChart ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c₀ ⟨centre zL, hp⟩ := by
    have hunit : ∀ k, IsUnit (w ⟨k, c₀ k⟩) := fun k => (hc₀ k).isUnit
    have hy : ∀ k, y ⟨k, c₀ k⟩ ≠ 0 := fun k => (hw.2 k (c₀ k) (hunit k)).1
    refine ⟨Finset.prod_ne_zero_iff.2 fun k _ => hy k, fun c' => ?_⟩
    show (∏ k, y ⟨k, c' k⟩) / (∏ k, y ⟨k, c₀ k⟩) ∈ regAt ξ _
    rw [← Finset.prod_div_distrib]
    refine prod_mem fun k _ => ?_
    obtain ⟨r', hr, -⟩ := (hw.2 k (c₀ k) (hunit k)).2 (c' k)
    exact reg_of_val hr hp
  obtain ⟨b, π, κ, hflag, -, hmb, hπ, hreg, hκ0, hκ, hκi, hcls⟩ :=
    GlobalTheory.T.exists_graded_sandwich_coordinates X Ω ξ K J y G Li M V r b₀ m i a e₀ hb₀ hS hD ⟨centre zL, hp⟩ c₀ hIC
  obtain ⟨hmi, hm0⟩ := inv_nat_reg (ξ := ξ) hp hm
  have hbl : ∀ l, b l ∈ M.lat ⟨centre zL, hp⟩ := fun l => by
    have h1 := (M.lat ⟨centre zL, hp⟩).smul_mem (⟨(m : Ω)⁻¹, hmi⟩ : regAt ξ ⟨centre zL, hp⟩) (hmb l)
    have h2 : (⟨(m : Ω)⁻¹, hmi⟩ : regAt ξ ⟨centre zL, hp⟩) • (m : Ω) • b l = b l := by
      show (m : Ω)⁻¹ • (m : Ω) • b l = b l
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rwa [h2] at h1
  have hπr : ∀ l, ∀ e ∈ M.lat ⟨centre zL, hp⟩, π l e ∈ regAt ξ ⟨centre zL, hp⟩ := fun l e he => by
    have h1 := mul_mem hmi (hreg l e he)
    rwa [← _root_.mul_assoc, inv_mul_cancel₀ hm0, _root_.one_mul] at h1
  obtain ⟨T, _, _, ⟨MT⟩⟩ := lieModel_exists X G L zL
  letI : Module (𝓞 L) T := Module.compHom T (algebraMap (𝓞 L) L)
  haveI : IsScalarTower (𝓞 L) L T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  subst hzL
  obtain ⟨j₀, hj₀, -⟩ := GlobalTheory.T.lie_model_existsUnique_semilinear X G (𝓞 L) L (algebraMap (𝓞 L) L) z B.carrier T MB MT
  let j : B.carrier →ₗ[𝓞 L] T :=
    { toFun := j₀, map_add' := j₀.map_add, map_smul' := fun c x => j₀.map_smulₛₗ c x }
  have hjj : ∀ x, MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x (MT.pt (j x)) := hj₀
  have hbc : IsBaseChange L j := GlobalTheory.T.lie_model_isBaseChange X G (𝓞 L) L z B.carrier T MB MT j hjj
  obtain ⟨hinj, hclr⟩ := clear_int j hbc
  obtain ⟨ev, hev, hevs, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring X G Ω ξ Li M L _ hp T MT hξ inferInstance
  obtain ⟨g, hg⟩ := GlobalTheory.T.lattice_regular_at_local_point X G Ω ξ Li M L _ hp T MT (π i) hξ (hπr i)
  obtain ⟨uκ, huκ⟩ := val_exists hp hκ
  obtain ⟨uκi, huκi⟩ := val_exists hp hκi
  have huκ0 : uκ ≠ 0 := by
    have h1 := val_mul huκ huκi
    rw [mul_inv_cancel₀ hκ0] at h1
    have h2 := val_unique hξ h1 (val_one hp)
    exact left_ne_zero_of_mul_eq_one h2
  have hdec : ∀ (n : ℕ) (e : Li) (he : e ∈ M.lat ⟨centre _, hp⟩), e ∈ flagStep Ω b n →
      ∃ ρ : Fin r → L, (∀ l, ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (π l e) (ρ l)) ∧ (∀ l : Fin r, n ≤ l → ρ l = 0) ∧
        ev ⟨e, he⟩ = ∑ l, ρ l • ev ⟨b l, hbl l⟩ := by
    intro n e he hn
    obtain ⟨h1, h2⟩ := flag_coord b π hπ n e hn
    choose ρ hρ using fun l => val_exists hp (hπr l e he)
    refine ⟨ρ, hρ, fun l hl => val_unique hξ (hρ l) (by rw [h2 l hl]; exact val_zero hp), ?_⟩
    have h3 : (⟨e, he⟩ : M.lat ⟨centre _, hp⟩) =
        ∑ l, (⟨π l e, hπr l e he⟩ : regAt ξ ⟨centre _, hp⟩) • (⟨b l, hbl l⟩ : M.lat ⟨centre _, hp⟩) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact h1
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun l _ => hevs _ _ _ (hρ l)
  have hval : ∀ (x : B.carrier) (e : Li) (v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G),
      M.ValAt _ e v → MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x v →
      ∃ he : e ∈ M.lat ⟨centre _, hp⟩, ev ⟨e, he⟩ = j x := by
    intro x e v h1 h2
    have h3 : v = MT.pt (j x) := by
      apply Over.OverMorphism.ext
      have h4 := hjj x
      unfold LieModel.Lifts at h2 h4
      rw [Category.comp_id] at h2 h4
      exact h2.trans h4.symm
    subst h3
    exact (hev e (j x)).1 h1
  have hgv : ∀ (e : Li) (he : e ∈ M.lat ⟨centre _, hp⟩) (ρ : L),
      ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (π i e) ρ → g (ev ⟨e, he⟩) = ρ :=
    fun e he ρ h => hg e _ ρ ((hev e _).2 ⟨he, rfl⟩) h
  have hgs : ∀ (c : 𝓞 L) (x : B.carrier), g (j (c • x)) = algebraMap (𝓞 L) L c * g (j x) := by
    intro c x
    rw [map_smul, ← algebraMap_smul L c (j x), map_smul, smul_eq_mul]
  let φ : F₁ →ₗ[𝓞 L] L :=
    { toFun := fun x => uκ * g (j (x : B.carrier))
      map_add' := fun x x' => by simp [mul_add]
      map_smul' := fun c x => by
        simp only [Submodule.coe_smul, hgs, RingHom.id_apply, Algebra.smul_def]
        ring }
  have hφ : ∀ x : F₁, φ x = uκ * g (j (x : B.carrier)) := fun _ => rfl
  refine ⟨φ, fun x => ⟨fun h0 => ?_, fun hx => ?_⟩, ?_⟩
  · have hg0 : g (j (x : B.carrier)) = 0 := by
      rw [hφ] at h0
      exact (mul_eq_zero.1 h0).resolve_left huκ0
    obtain ⟨a₁, ha₁, hsp⟩ := (hF₁ x).1 x.2
    let W : Submodule L T := Submodule.span L
      (Set.range fun l : {l : Fin r // (l : ℕ) < i} => ev ⟨b l.1, hbl l.1⟩)
    have hWm : ∀ l : Fin r, (l : ℕ) < i → ev ⟨b l, hbl l⟩ ∈ W := fun l hl =>
      Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
    have hW : ∀ t ∈ Submodule.span (𝓞 L) {x' | ∃ e ∈ flagStep Ω b₀ (i + 1),
        ∃ v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G,
        M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e v ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x' v},
        j t - g (j t) • ev ⟨b i, hbl i⟩ ∈ W := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨e, he, v, h1, h2⟩ := ht
        obtain ⟨hl, hj⟩ := hval t e v h1 h2
        obtain ⟨ρ, hρ, hz, hs⟩ := hdec (i + 1) e hl (by rw [hflag]; exact he)
        rw [← hj, hgv e hl _ (hρ i), hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
        refine sum_mem fun l hl' => ?_
        have hne : l ≠ i := Finset.ne_of_mem_erase hl'
        rcases lt_or_ge (l : ℕ) i with h3 | h3
        · exact Submodule.smul_mem _ _ (hWm l h3)
        · have : (i : ℕ) + 1 ≤ l := by
            have : (l : ℕ) ≠ i := fun h => hne (Fin.ext h)
            omega
          rw [hz l this, zero_smul]
          exact zero_mem _
      | zero => simp
      | add t t' _ _ h1 h2 =>
        have := add_mem h1 h2
        convert this using 1
        simp only [map_add, add_smul]
        abel
      | smul c t _ h1 =>
        have := Submodule.smul_mem _ (algebraMap (𝓞 L) L c) h1
        convert this using 1
        rw [hgs, smul_sub, smul_smul, map_smul, algebraMap_smul]
    have h2 : j (a₁ • (x : B.carrier)) ∈ W := by
      have := hW _ hsp
      rwa [hgs, hg0, mul_zero, zero_smul, sub_zero] at this
    have hS₀ : ∀ l : {l : Fin r // (l : ℕ) < i}, ∃ (n : ℕ) (t : B.carrier), n ≠ 0 ∧
        t ∈ {x' | ∃ e ∈ flagStep Ω b₀ i, ∃ v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G,
          M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e v ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x' v} ∧
        j t = n • ev ⟨b l.1, hbl l.1⟩ := by
      intro l
      obtain ⟨n, t, hn, ht⟩ := hclr (ev ⟨b l.1, hbl l.1⟩)
      have hnl : n • b l.1 ∈ M.lat ⟨centre _, hp⟩ := AddSubmonoid.nsmul_mem (M.lat ⟨centre _, hp⟩).toAddSubmonoid (hbl l.1) n
      refine ⟨n, t, hn, ⟨n • b l.1, ?_, MT.pt (j t), (hev _ _).2 ⟨hnl, ?_⟩, hjj t⟩, ht⟩
      · rw [← hflag]
        exact AddSubmonoid.nsmul_mem (flagStep Ω b i).toAddSubmonoid (Submodule.subset_span ⟨l.1, l.2, rfl⟩) n
      · rw [ht, ← map_nsmul]
        rfl
    obtain ⟨d, t, hd, ht, hjt⟩ := clear_span j _ _ hS₀ _ h2
    have h3 : t = d • a₁ • (x : B.carrier) := hinj (by rw [hjt]; exact (map_smul j d _).symm)
    exact (hF₀ x).2 ⟨d * a₁, mul_ne_zero hd ha₁, by rw [mul_smul, ← h3]; exact ht⟩
  · obtain ⟨a₁, ha₁, hsp⟩ := (hF₀ x).1 hx
    have hZ : ∀ t ∈ Submodule.span (𝓞 L) {x' | ∃ e ∈ flagStep Ω b₀ i,
        ∃ v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G,
        M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e v ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x' v},
        g (j t) = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨e, he, v, h1, h2⟩ := ht
        obtain ⟨hl, hj⟩ := hval t e v h1 h2
        obtain ⟨ρ, hρ, hz, -⟩ := hdec i e hl (by rw [hflag]; exact he)
        rw [← hj, hgv e hl _ (hρ i), hz i le_rfl]
      | zero => simp
      | add t t' _ _ h1 h2 => simp [h1, h2]
      | smul c t _ h1 => rw [hgs, h1, mul_zero]
    have h1 := hZ _ hsp
    rw [hgs] at h1
    have h2 : algebraMap (𝓞 L) L a₁ ≠ 0 := by simpa using ha₁
    rw [hφ, (mul_eq_zero.1 h1).resolve_left h2, mul_zero]
  · intro x e v t u he h1 h2 hc hu
    obtain ⟨hl, hj⟩ := hval x e v h1 h2
    obtain ⟨ρ, hρ⟩ := val_exists hp (hπr i e hl)
    have h3 : g (j (x : B.carrier)) = ρ := by rw [← hj]; exact hgv e hl ρ hρ
    have h4 := val_mul hρ huκ
    rw [← hcls e t he hc] at h4
    rw [hφ, h3, val_unique hξ hu h4, mul_comm]
end GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
