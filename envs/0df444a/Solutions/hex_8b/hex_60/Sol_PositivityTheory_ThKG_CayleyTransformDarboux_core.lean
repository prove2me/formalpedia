-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:03:20.36691+00:00
-- url     : https://prove2.me/submissions/0c10ac28-54f9-4011-bf4b-443c69d6acee

import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_1e.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
import Theorems.hex_f6.hex_46.Thm_P2M_PositivityTheory_ThKG_CayleyTransformDarboux_single_mulVec__71867cc61335
import Theorems.hex_84.hex_bc.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_conj_single
import Theorems.hex_e6.hex_99.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_conj_upq
import Theorems.hex_b5.hex_c4.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_embeddingMatrix_mulVec
import Theorems.hex_45.hex_d8.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_embedding_transpose_vector_zero
import Theorems.hex_e5.hex_04.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_tPP
import Theorems.hex_84.hex_61.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_transpose_mulVec_y_eq_zero
import Theorems.hex_f6.hex_e9.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_FD_levi
import Theorems.hex_1f.hex_6e.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_FD_unip
import Theorems.hex_1e.hex_bd.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_J_single
import Theorems.hex_71.hex_cb.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_eq_of_inf
import Theorems.hex_3b.hex_30.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exists_frame
import Theorems.hex_a0.hex_50.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exists_mod
import Theorems.hex_12.hex_32.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exists_torus
import Theorems.hex_1d.hex_94.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_incM_map
import Theorems.hex_d5.hex_f2.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_par_line
import Theorems.hex_14.hex_4e.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sg_l
import Theorems.hex_41.hex_54.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sg_r
import Theorems.hex_0f.hex_cc.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sg_sq
import Theorems.hex_28.hex_37.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_single_J
import Theorems.hex_cb.hex_c2.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_single_prop
import Theorems.hex_a0.hex_b7.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_single_upq
import Theorems.hex_3f.hex_8b.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_star_sg
import Theorems.hex_2d.hex_80.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_upq_split
import Theorems.hex_9b.hex_76.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_zero_upq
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
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift PositivityTheory.ThKG.Loc
open FockH1Action (Mat Ix cPair)
open Formalism.BasicNotions.TH (upq Jm)
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R S R₁ S₁ d d₁ : ℕ}
variable {B : Base F E} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {m : Emb R S R₁ S₁}
  {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ} {C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R₁ S₁) ℂ}
  {n n' : InfinitePlace F → ℂ}
theorem solution (hD : Dic) {a a' a₁ a₁' : ℕ} {G : Geo σ a a'} {G₁ : Geo σ a₁ a₁'} {X : Chars F E} {om om' om₁ om₁'}
    {Rm : RealMaps F a a'} {Rm₁ : RealMaps F a₁ a₁'} (hT : IsTriple B G X om om') (hR : IsRealMaps B G om om' Rm)
    (hT₁ : IsTriple B G₁ X om₁ om₁') (hR₁ : IsRealMaps B G₁ om₁ om₁' Rm₁) {H' : Plane E (a + a') (a₁ + a₁')} {i₀ i₁ : ℕ}
    (hH : H'.IsAdapted σ B G.W G₁.W i₀ i₁) (m : Emb (a₁ + a₁' - (G₁.p + G₁.q) + 1) (G₁.p + G₁.q + 1)
      (a₁ + a₁' - (G₁.p + G₁.q)) (G₁.p + G₁.q)) (hs : ∀ b, sg (m.e b) = sg b) (hy : G₁.p + G₁.q + 1 = G.p + G.q)
    (hΛ : ∀ w b, lamW B (a - G.p) G.p _ _ w (m.e b) = lamW B (a₁ - G₁.p) G₁.p _ _ w b) {χ : Chr F E} {k} (hχ : HasExp B.emb χ k)
    (r : ℝ) {lam lam' : Rm.Pi →ₗ[ℂ] Rm₁.Pi} (h : IsArchimedeanLocalEquivariantMap B G.M G₁.M om om₁ H' χ r Rm.p Rm₁.p lam)
    (h' : IsArchimedeanLocalEquivariantMap B G.M G₁.M om om₁ H' χ r Rm.p Rm₁.p lam') (h0 : lam ≠ 0) : ∃ c : ℂ, lam' = c • lam := by
  have hc := hT.base.cm
  have rk := hH.rank
  have b1 := hT₁.geo.aBig
  choose C₁ hC₁ hθ₁ using fun w => hD.frame _ _ _ _ _ (hT₁.geo.hW.sig w) (hT₁.geo.hW.cartan w)
  have fm : ∀ (w) (x y : Fin (a + a') → E), hf (Complex.I • G.W.J.map (B.emb w).1) (fun i => (B.emb w).1 (x i))
      (fun i => (B.emb w).1 (y i)) = Complex.I * (B.emb w).1 (form σ G.W.J x y) := fun w x y => by
    simp only [hf, form, dotProduct, Matrix.mulVec, map_sum, map_mul, hc.2.2.2, Finset.mul_sum, Matrix.smul_apply,
      Matrix.map_apply, Pi.star_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Complex.star_def]; ring
  have col : ∀ j, H'.ι *ᵥ Pi.single j 1 = fun r => H'.ι r j := fun j => Matrix.mulVec_single_one _ _
  choose c' c0' hcy using fun w => (hH.cartan w).2
  have ex := fun w => exists_frame m hs (d := a + a') (by omega) (M := Complex.I • G.W.J.map (B.emb w).1)
      (fun i j => by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_mul']
        rw [← hc.2.2.2, hT.geo.hW.skew, Complex.star_def, Complex.conj_I, map_neg, neg_mul_neg])
      (hT.geo.hW.cartan w) (x := fun i => (B.emb w).1 (H'.x i)) (y := fun i => (B.emb w).1 (H'.y i))
      (ι := H'.ι.map (B.emb w).1)
      (fun e => by
        have := fm w H'.x H'.y
        rw [e, hH.xy] at this
        rw [map_one, mul_one, hf, zero_dotProduct] at this
        exact Complex.I_ne_zero this.symm)
      (by rw [fm, hH.xx]; simp) (c0' w) (hcy w)
      (fun j => by
        have := fm w (H'.ι *ᵥ Pi.single j 1) H'.x
        rw [(hH.orth _).1, col] at this
        simpa using this)
      (fun j => by
        have := fm w (H'.ι *ᵥ Pi.single j 1) H'.y
        rw [(hH.orth _).2, col] at this
        simpa using this)
      (by
        rw [← hH.gram, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_map]
        congr 2
        ext i j
        exact (hc.2.2.2 _ _).symm)
      (hH.cartan w).1 (hC₁ w) (hθ₁ w)
  choose C n n' hC hθ n0 hx hy' hι using ex
  have fd : FD (σ := σ) B H' m C C₁ n n' := ⟨hc, n0, hx, hy', hι, fun w => (hC₁ w).2⟩
  have hC' : ∀ w, IsFrame (Complex.I • (incM F G.W.J).map (piInf (B.emb w))) (C w) := fun w => by rw [incM_map]; exact hC w
  have hC₁' : ∀ w, IsFrame (Complex.I • (incM F G₁.W.J).map (piInf (B.emb w))) (C₁ w) := fun w => by
    rw [incM_map]; exact hC₁ w
  obtain ⟨act, f, hM, ha⟩ := exists_mod hD hT hR (by omega) hy C hC' hθ
  obtain ⟨act₁, f₁, hM₁, ha₁⟩ := exists_mod hD hT₁ hR₁ (by omega) rfl C₁ hC₁' hθ₁
  have tor := fun l => exists_torus hc B.emb l χ hχ r
  choose t c ht hd using tor
  have onto : ∀ v : Rm.Pi, ∃ f ∈ G.M.Pol B.ψ B.emb, Rm.p f = v := fun v => (hR.quot.onto ▸ Submodule.mem_top : v ∈ _)
  have onto₁ : ∀ v : Rm₁.Pi, ∃ f ∈ G₁.M.Pol B.ψ B.emb, Rm₁.p f = v := fun v => (hR₁.quot.onto ▸ Submodule.mem_top : v ∈ _)
  have c0 : c 0 = 0 := by
    refine (hd 0).unique ?_
    have : ∀ s, t 0 s = 1 := fun s => Units.ext (eq_of_inf hc B.emb (ht 0 s).1 fun w => by simp [(ht 0 s).2])
    simp only [this]
    exact hasDerivAt_const _ _
  have ij : (Sum.inl m.i : Ix _ _) ≠ Sum.inr m.j := Sum.inl_ne_inr
  have par : ∀ D : Rm.Pi →ₗ[ℂ] Rm₁.Pi, IsArchimedeanLocalEquivariantMap B G.M G₁.M om om₁ H' χ r Rm.p Rm₁.p D →
      IsPar m act act₁ (fun w => -Complex.I * c (Pi.single w Complex.I)) (fun w => c (Pi.single w 1)) D := by
    intro D hP
    have L : ∀ Y Y₁ l, (∀ w, Y w ∈ upq _ _) → (∀ w, Y₁ w ∈ upq _ _) → (∀ w, Y w *ᵥ m.x = l w • m.x) →
        (∀ w, Y w *ᵥ m.y = (-star (l w)) • m.y) → (∀ w, Y w * m.P = m.P * Y₁ w) →
        ∀ v, D (act Y v) = c l • D v + act₁ Y₁ (D v) := by
      intro Y Y₁ l u1 u2 h1 h2 h3 v
      obtain ⟨γ, hγ, hg⟩ := hD.line F E σ _ _ _ B.emb _ Complex.I C hc hC' Y u1
      obtain ⟨γ₁, hγ₁, hg₁⟩ := hD.line F E σ _ _ _ B.emb _ Complex.I C₁ hc hC₁' Y₁ u2
      obtain ⟨g, hg0, rfl⟩ := onto v
      obtain ⟨g₁, hg₁0, e⟩ := onto₁ (D (Rm.p g))
      obtain ⟨g', q1, q2⟩ := ha γ hγ Y hg g hg0
      obtain ⟨g₁', q3, q4⟩ := ha₁ γ₁ hγ₁ Y₁ hg₁ g₁ hg₁0
      rw [← q2, ← e, ← q4]
      exact hP.levi γ hγ γ₁ hγ₁ (t l) (fun s => fd.levi hγ hg hγ₁ hg₁ h1 h2 h3 s _ (ht l s).1 (ht l s).2) _ (hd l) g hg0 g₁ hg₁0
        g' g₁' q1 q3 e.symm
    have U : ∀ w Y, Y ∈ upq _ _ → Y *ᵥ m.x = 0 → (∀ u, ∃ a : ℂ, Y *ᵥ (m.P *ᵥ u) = a • m.x) →
        ∀ v, D (act (Pi.single w Y) v) = 0 := by
      intro w Y u1 h1 h2 v
      obtain ⟨γ, hγ, hg⟩ := hD.line F E σ _ _ _ B.emb _ Complex.I C hc hC' _ (single_upq w u1)
      obtain ⟨g, hg0, rfl⟩ := onto v
      obtain ⟨g', q1, q2⟩ := ha γ hγ _ hg g hg0
      rw [← q2]
      exact hP.unip γ hγ (fd.unip hγ hg (single_prop (fun Z (_ : ℂ) => Z *ᵥ m.x = 0) w (a' := 0) h1 (by simp))
        (single_prop (fun Z (_ : ℂ) => ∀ u, ∃ a : ℂ, Z *ᵥ (m.P *ᵥ u) = a • m.x) w (a' := 0) h2 fun u => ⟨0, by simp⟩)) g hg0 g' q1
    have T : ∀ w Y (l : ℂ), Y ∈ upq _ _ → Y *ᵥ m.x = l • m.x → Y *ᵥ m.y = (-star l) • m.y → (∀ u, Y *ᵥ (m.P *ᵥ u) = 0) →
        ∀ v, D (act (Pi.single w Y) v) = c (Pi.single w l) • D v := by
      intro w Y l u1 h1 h2 h3 v
      have := L (Pi.single w Y) 0 (Pi.single w l) (single_upq w u1) (fun _ => zero_upq _ _)
        (single_prop (fun Z (l : ℂ) => Z *ᵥ m.x = l • m.x) w h1 (by simp))
        (single_prop (fun Z (l : ℂ) => Z *ᵥ m.y = (-star l) • m.y) w h2 (by simp))
        (fun i => Matrix.ext_iff_mulVec.2 fun u => by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi.zero_apply, Matrix.zero_mulVec, Matrix.mulVec_zero]
          exact single_prop (fun Z (_ : ℂ) => Z *ᵥ (m.P *ᵥ u) = 0) w (a' := 0) (h3 u) (Matrix.zero_mulVec _) i) v
      simpa using this
    have xi : m.x (.inl m.i) = 1 ∧ m.x (.inr m.j) = 1 ∧ m.y (.inl m.i) = 1 ∧ m.y (.inr m.j) = -1 ∧ ∀ b, m.x (m.e b) = 0 := by
      simp [Emb.x, Emb.y, Pi.single_eq_of_ne (m.ne_i _), Pi.single_eq_of_ne (m.ne_j _)]
    have N : ∀ w b (s : ℂ) v, s • D (act (un w (m.e b) (.inl m.i) - un w (m.e b) (.inr m.j)) v) -
        (star s * sg (m.e b)) • D (act (un w (.inl m.i) (m.e b) + un w (.inr m.j) (m.e b)) v) = 0 := fun w b s v => by
      have := U w (s • (Matrix.single (m.e b) (.inl m.i) 1 - Matrix.single (m.e b) (.inr m.j) 1) -
          (star s * sg (m.e b)) • (Matrix.single (.inl m.i) (m.e b) 1 + Matrix.single (.inr m.j) (m.e b) 1))
        (by
          simp only [upq, Set.mem_setOf_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_single, star_one, star_mul', star_star, star_sg, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
            Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, J_single, single_J, sg_l, sg_r]
          module)
        (by simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, single_mulVec', xi]; simp)
        (fun u => ⟨-(star s * sg (m.e b) * u b), by
          simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, single_mulVec', m.embeddingMatrix_mulVec, Emb.x]
          module⟩) v
      simpa only [Pi.single_sub, Pi.single_smul, Pi.single_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        un, map_add, LinearMap.add_apply] using this
    have sg0 : ∀ b, sg (m.e b) ≠ 0 := fun b e => by simpa [e] using sg_sq (m.e b)
    refine ⟨fun w a b v => ?_, fun w v => ?_, fun w v => ?_, fun w v => ?_, fun w b v => ?_, fun w b v => ?_⟩
    · have key : ∀ Y : Mat _ _, D (act (Pi.single w (m.P * Y * m.Pᵀ)) v) = act₁ (Pi.single w Y) (D v) := by
        have k1 : ∀ Y ∈ upq _ _, D (act (Pi.single w (m.P * Y * m.Pᵀ)) v) = act₁ (Pi.single w Y) (D v) := fun Y hY => by
          have := L (Pi.single w (m.P * Y * m.Pᵀ)) (Pi.single w Y) 0 (single_upq w (m.conj_upq hs hY)) (single_upq w hY)
            (single_prop (fun Z (_ : ℂ) => Z *ᵥ m.x = (0 : ℂ) • m.x) w (a' := 0)
              (by rw [← Matrix.mulVec_mulVec, m.embedding_transpose_vector_zero]; simp) (by simp))
            (single_prop (fun Z (_ : ℂ) => Z *ᵥ m.y = (-star (0 : ℂ)) • m.y) w (a' := 0)
              (by rw [← Matrix.mulVec_mulVec, m.transpose_mulVec_y_eq_zero]; simp) (by simp))
            (single_prop (fun Z Z₁ => Z * m.P = m.P * Z₁) w (by rw [Matrix.mul_assoc, m.tPP, Matrix.mul_one]) (by simp)) v
          rwa [c0, zero_smul, zero_add] at this
        intro Y
        obtain ⟨Y₁, h₁, Y₂, h₂, rfl⟩ := upq_split Y
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Pi.single_add, Pi.single_smul, map_add,
          map_smul, LinearMap.add_apply, LinearMap.smul_apply, k1 _ h₁, k1 _ h₂]
      have := key (Matrix.single a b 1)
      rwa [m.conj_single] at this
    · have := T w (Complex.I • (Matrix.single (.inl m.i) (.inl m.i) 1 + Matrix.single (.inr m.j) (.inr m.j) 1)) Complex.I
        (by
          simp only [upq, Set.mem_setOf_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_single, star_one, Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.smul_mul,
            Matrix.mul_add, Matrix.mul_smul, J_single, single_J, sg_l, sg_r, map_one]
          module)
        (by simp only [Matrix.add_mulVec, Matrix.smul_mulVec, single_mulVec', xi]; simp [Emb.x])
        (by simp only [Matrix.add_mulVec, Matrix.smul_mulVec, single_mulVec', xi]; simp [Emb.y, sub_eq_add_neg])
        (fun u => by simp only [Matrix.add_mulVec, Matrix.smul_mulVec, single_mulVec', m.embeddingMatrix_mulVec]; simp) v
      rw [Pi.single_smul, map_smul, LinearMap.smul_apply, map_smul, Pi.single_add] at this
      rw [mul_smul, ← this, smul_smul]
      simp [un]
    · have := T w (Matrix.single (.inl m.i) (.inr m.j) 1 + Matrix.single (.inr m.j) (.inl m.i) 1) 1
        (by
          simp only [upq, Set.mem_setOf_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_one, Matrix.add_mul,
            Matrix.mul_add, J_single, single_J, sg_l, sg_r]
          module)
        (by simp only [Matrix.add_mulVec, single_mulVec', xi]; simp [Emb.x])
        (by simp only [Matrix.add_mulVec, single_mulVec', xi]; simp [Emb.y, neg_add_eq_sub])
        (fun u => by simp only [Matrix.add_mulVec, single_mulVec', m.embeddingMatrix_mulVec]; simp) v
      rwa [Pi.single_add] at this
    · have := U w (Complex.I • (Matrix.single (.inl m.i) (.inl m.i) 1 - Matrix.single (.inl m.i) (.inr m.j) 1 +
          Matrix.single (.inr m.j) (.inl m.i) 1 - Matrix.single (.inr m.j) (.inr m.j) 1))
        (by
          simp only [upq, Set.mem_setOf_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_single, star_one, Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.smul_mul,
            Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, J_single, single_J, sg_l, sg_r, map_one]
          module)
        (by simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, single_mulVec', xi]; simp)
        (fun u => ⟨0, by simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, single_mulVec', m.embeddingMatrix_mulVec]; simp⟩) v
      rw [Pi.single_smul, map_smul, LinearMap.smul_apply, map_smul, Pi.single_sub, Pi.single_add, Pi.single_sub,
        smul_eq_zero] at this
      exact this.resolve_left Complex.I_ne_zero
    · have a1 := N w b 1 v
      have a2 := N w b Complex.I v
      rw [Complex.star_def, Complex.conj_I] at a2
      rw [star_one] at a1
      have : (2 * Complex.I) • D (act (un w (m.e b) (.inl m.i) - un w (m.e b) (.inr m.j)) v) = 0 := by
        linear_combination (norm := module) Complex.I • a1 + a2
      exact (smul_eq_zero.1 this).resolve_left (by simp)
    · have a1 := N w b 1 v
      have a2 := N w b Complex.I v
      rw [Complex.star_def, Complex.conj_I] at a2
      rw [star_one] at a1
      have : (2 * Complex.I * sg (m.e b)) • D (act (un w (.inl m.i) (m.e b) + un w (.inr m.j) (m.e b)) v) = 0 := by
        linear_combination (norm := module) a2 - Complex.I • a1
      exact (smul_eq_zero.1 this).resolve_left (by simp [sg0])
  exact par_line hM hM₁ (fun w b => congrArg _ (hΛ w b)) (par _ h) (par _ h') h0
