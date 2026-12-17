-- Prove2me | solution 1 for DownstreamSwap.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:44:11.037198+00:00
-- url     : https://prove2.me/submissions/c2f6c211-84e3-4a77-9cda-dba173651027

import Theorems.hex_50.hex_7e.Thm_DownstreamSwap_one_round
import Theorems.hex_6a.hex_3a.Thm_DownstreamSwap_uniform
import Theorems.hex_9b.hex_18.Thm_DownstreamSwap_lemma_13
open MeasureTheory ProbabilityTheory DownstreamSwap
private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev H (d t : ℕ) := Fin t → V d × V d

private def hist {d : ℕ} (g : V d ≃ᵐ V d) (t : ℕ) : H d t ≃ᵐ H d t :=
  MeasurableEquiv.piCongrRight (fun _ => g.prodCongr g)

private noncomputable def transport {d : ℕ} (g : V d ≃ᵐ V d) (F : Strategy d) : Strategy d :=
  fun t => ((F t).comap (hist g t).symm (hist g t).symm.measurable).map g

private lemma tr_apply {d : ℕ} (g : V d ≃ᵐ V d) (F : Strategy d) (t : ℕ) (h : H d t) :
    transport g F t h = (F t ((hist g t).symm h)).map g :=
  Kernel.map_apply _ g.measurable _

private lemma tr_valid {d : ℕ} {C D : Set (V d)} (g : V d ≃ᵐ V d) (hCD : g ⁻¹' D = C)
    {F : Strategy d} (hf : IsStrategyIn C F) : IsStrategyIn D (transport g F) := by
  intro t
  haveI := (hf t).1
  refine ⟨Kernel.IsMarkovKernel.map _ g.measurable,fun h => ?_⟩
  rw [tr_apply,g.measurableEmbedding.map_apply,Set.preimage_compl,hCD]
  exact (hf t).2 _

private lemma law_prob {d : ℕ} {F A : Strategy d} (hf : ∀ t, IsMarkovKernel (F t))
    (ha : ∀ t, IsMarkovKernel (A t)) (t : ℕ) : IsProbabilityMeasure (law F A t) := by
  induction t with
  | zero => unfold law; infer_instance
  | succ t ih =>
    haveI := hf t
    haveI := ha t
    exact Measure.isProbabilityMeasure_map (measurable_append t).aemeasurable

private lemma law_congr {d : ℕ} (g : V d ≃ᵐ V d) (F A G B : Strategy d)
    (hf : ∀ t, IsMarkovKernel (F t)) (ha : ∀ t, IsMarkovKernel (A t))
    (hg : ∀ t, IsMarkovKernel (G t)) (hb : ∀ t, IsMarkovKernel (B t))
    (fmap : ∀ t h, G t (hist g t h) = (F t h).map g)
    (amap : ∀ t h, B t (hist g t h) = (A t h).map g) (t : ℕ) :
    law G B t = (law F A t).map (hist g t) := by
  induction t with
  | zero =>
    rw [law,law,Measure.map_dirac' (hist g 0).measurable]
    congr 1; exact Subsingleton.elim _ _
  | succ t ih =>
    haveI := hf t
    haveI := ha t
    haveI := hg t
    haveI := hb t
    haveI := law_prob hf ha t
    haveI := law_prob hg hb t
    let app (p : H d t × (V d × V d)) : H d (t+1) := Fin.snoc p.1 p.2
    have happ : Measurable app := measurable_append t
    ext s hs
    rw [law,law,Measure.map_apply (hist g _).measurable hs,Measure.map_apply happ hs,
      Measure.map_apply happ ((hist g _).measurable hs),Measure.compProd_apply (happ hs),
      Measure.compProd_apply (happ ((hist g _).measurable hs)),ih,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (happ hs)) (hist g t).measurable]
    apply lintegral_congr
    intro h
    rw [Kernel.prod_apply,Kernel.prod_apply,fmap,amap,Measure.map_prod_map _ _ g.measurable g.measurable,
      Measure.map_apply (g.measurable.prodMap g.measurable) ((happ hs).preimage measurable_prodMk_left)]
    congr 1
    ext z
    change (app (hist g t h, (g z.1,g z.2)) ∈ s) ↔ (hist g (t+1) (app (h,z)) ∈ s)
    suffices app (hist g t h,(g z.1,g z.2)) = hist g (t+1) (app (h,z)) by rw [this]
    exact (Fin.comp_snoc (Prod.map (⇑g) (⇑g)) h z).symm

private lemma aff_comp {d : ℕ} {C D : Set (V d)} (e : V d ≃ᵃ[ℝ] V d)
    (h : Set.MapsTo e C D) {f : V d → ℝ} (hf : IsAffineOn D f) :
    IsAffineOn C (f ∘ e) := by
  intro x hx y hy a ha ha'
  have he := e.apply_lineMap y x a
  simp only [AffineMap.lineMap_apply_module] at he
  simpa only [Function.comp_apply,add_comm (a • x),he,add_comm ((1-a) • e y)] using
    (show f (e (a • x + (1-a) • y)) = _ by
      rw [add_comm (a • x),he,add_comm ((1-a) • e y)]
      exact hf _ (h hx) _ (h hy) _ ha ha')

private lemma util_comp {d k : ℕ} {C D : Set (V d)} (e : V d ≃ᵃ[ℝ] V d)
    (h : Set.MapsTo e C D) {u : Fin k → V d → ℝ} (hu : IsUtility D u) :
    IsUtility C (fun a => u a ∘ e) :=
  fun a => ⟨aff_comp e h (hu a).1, fun x hx => (hu a).2 _ (h hx)⟩

private lemma mdsr_transform {d t : ℕ} (e : V d ≃ᵃ[ℝ] V d) (C : Set (V d)) (k : ℕ) [NeZero k]
    (h : H d t) : mdsr C k h = mdsr (e '' C) k (fun i => (e (h i).1,e (h i).2)) := by
  let E : {u : Fin k → V d → ℝ // IsUtility C u} ≃
      {u : Fin k → V d → ℝ // IsUtility (e '' C) u} :=
    { toFun := fun u => ⟨fun a => u.val a ∘ e.symm,util_comp e.symm (by rintro _ ⟨x,hx,rfl⟩; simpa) u.property⟩
      invFun := fun u => ⟨fun a => u.val a ∘ e, util_comp (D := e '' C) e (fun _ hx => ⟨_,hx,rfl⟩) u.property⟩
      left_inv := by intro u; ext a x; simp
      right_inv := by intro u; ext a x; simp }
  unfold mdsr
  apply E.surjective.iSup_congr
  intro u
  have hbr (x : V d) : br (fun a => u.val a ∘ e.symm) (e x) = br u.val x := by
    unfold br
    congr 1
    ext a
    simp
  change dsr _ (fun a => u.val a ∘ e.symm) = dsr h u.val
  simp only [dsr,hbr,Function.comp_apply,e.symm_apply_apply]

private lemma reverse_map {d : ℕ} (g : V d ≃ᵐ V d) (A : Strategy d) (t : ℕ) (h : H d t) :
    A t (hist g.symm t h) = ((transport g A t) h).map g.symm := by
  rw [tr_apply,Measure.map_map g.symm.measurable g.measurable]
  have hid : (g.symm ∘ g : V d → V d) = id := by funext x; simp
  rw [hid,Measure.map_id]
  rfl

theorem solution :
    ∀ d : ℕ, 1 ≤ d → ∃ Cd : ℝ, 0 < Cd ∧ ∀ T : ℕ, 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      (2 ≤ T ∨ Module.finrank ℝ (vectorSpan ℝ C) ≤ 2) →
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        ∀ δ : ℝ, 0 < δ →
          law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
              ∀ (k : ℕ) [NeZero k], mdsr C k π ≤
                Cd * (k : ℝ) ^ ((((d + 1) / 2 : ℕ) : ℝ) / 2) * Real.sqrt (T * Real.log (T / δ)))} ≤
            ENNReal.ofReal δ := by
  intro d hd
  let L : ℝ := d * Real.sqrt d
  let M : ℝ := 40*d*(1+L)
  let Cd := M+2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  refine ⟨Cd,hCd,?_⟩
  intro T ht C hne hc hcomp hcube hdim
  let α := ((((d+1)/2:ℕ):ℝ)/2)
  have hα : 1/2 ≤ α := by dsimp [α]; gcongr; exact_mod_cast (show 1 ≤ (d+1)/2 by omega)
  have hr (k : ℕ) [NeZero k] : 1 ≤ (k:ℝ)^α :=
    Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))) (by linarith)
  by_cases ht2 : 2 ≤ T
  swap
  · have hT : T = 1 := by omega
    subst T
    obtain ⟨F,hF,h⟩ := one_round d hd C hne hc hcomp (hdim.resolve_left ht2)
    refine ⟨F,hF,fun A hA δ hδ => (measure_mono ?_).trans (h A hA δ hδ)⟩
    intro π hbad hgood
    apply hbad
    refine ⟨hgood.1,?_⟩
    intro k hk
    apply (hgood.2 k).trans
    simp only [Nat.cast_one,one_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (show 2 ≤ Cd by dsimp [Cd]; linarith).trans (le_mul_of_one_le_right hCd.le (hr k))
  obtain ⟨e,hcube',hlip⟩ := (lemma_13 d C hc hcomp).1
  let D := e '' C
  let g : V d ≃ᵐ V d := e.toContinuousAffineEquiv.toHomeomorph.toMeasurableEquiv
  have hCD : g ⁻¹' D = C := e.injective.preimage_image C
  have hDC : g.symm ⁻¹' C = D := by
    ext x
    change e.symm x ∈ C ↔ x ∈ e '' C
    constructor
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
    · rintro ⟨x,hx,rfl⟩; simpa
  have hLipD : IsLipBound D L := by
    intro f hf hb x hx y hy
    have h := hlip (f ∘ e) (aff_comp (D := D) e (fun z hz => ⟨z,hz,rfl⟩) hf)
      (fun z hz => hb _ ⟨z,hz,rfl⟩) x hx y hy
    simpa only [Function.comp_apply,e.apply_symm_apply] using h
  obtain ⟨G,hG,h⟩ := uniform d T hd ht2 D (hne.image e) (hc.affine_image e.toAffineMap)
    (hcomp.image e.continuous_of_finiteDimensional) hcube'
  let F := transport g.symm G
  have hF : IsStrategyIn C F := tr_valid g.symm hDC hG
  refine ⟨F,hF,?_⟩
  intro A hA δ hδ
  let B := transport g A
  have hB : IsStrategyIn D B := tr_valid g hCD hA
  have he := law_congr g.symm G B F A (fun t => (hG t).1) (fun t => (hB t).1)
    (fun t => (hF t).1) (fun t => (hA t).1)
    (fun t x => by rw [show F = transport g.symm G from rfl,tr_apply,(hist g.symm t).symm_apply_apply])
    (reverse_map g A) T
  rw [he,(hist g.symm T).measurableEmbedding.map_apply]
  refine (measure_mono ?_).trans (h B hB L hL hLipD δ hδ)
  intro π hbad hgood
  apply hbad
  refine ⟨fun t => ⟨?_,?_⟩,?_⟩
  · exact (show g.symm (π t).1 ∈ C from (show (π t).1 ∈ g.symm ⁻¹' C by rw [hDC]; exact (hgood.1 t).1))
  · exact (show g.symm (π t).2 ∈ C from (show (π t).2 ∈ g.symm ⁻¹' C by rw [hDC]; exact (hgood.1 t).2))
  · intro k hk
    have eqr := mdsr_transform e C k (hist g.symm T π)
    have heπ : (fun i => (e ((hist g.symm T π i).1),e ((hist g.symm T π i).2))) = π := by
      funext i; change (e (e.symm (π i).1),e (e.symm (π i).2)) = π i; simp
    rw [eqr,heπ]
    apply (hgood.2 k).trans
    rw [mul_assoc (k:ℝ),Real.sqrt_mul (Nat.cast_nonneg k),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hpow : Real.sqrt k ≤ (k:ℝ)^α := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))) hα
    exact mul_le_mul (show M ≤ Cd by dsimp [Cd]; linarith) hpow (Real.sqrt_nonneg _) hCd.le
