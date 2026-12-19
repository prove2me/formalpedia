-- Prove2me | solution 1 for PlaceboDiscontinuity.theorem_2_tau_identified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:32.800347+00:00
-- url     : https://prove2.me/submissions/723f2bfd-9083-4b23-a5a6-c6c03d6330c3

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem sideBase (s : Side) : sideFilter s = 𝓝[halfLine s] (0:ℝ) := by cases s <;> rfl

private theorem sideMeas (s : Side) : MeasurableSet (halfLine s) := by
  cases s; exact measurableSet_Ioi; exact measurableSet_Iio

private theorem sideScale (s : Side) {u h : ℝ} (hh : 0 < h) :
    h*u ∈ halfLine s ↔ u ∈ halfLine s := by
  cases s
  · exact mul_pos_iff_of_pos_left hh
  · change h * u < 0 ↔ u < 0
    exact ⟨fun hu => lt_of_not_ge fun h' => hu.not_ge (mul_nonneg hh.le h'), mul_neg_of_pos_of_neg hh⟩

private theorem oneSide {s : Side} {A : ℝ → ℝ} (hl : HasSideLim s A) :
    Tendsto A (sideFilter s) (𝓝 (sideLim s A)) := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  obtain ⟨L,h⟩ := hl
  rw [sideLim,h.limUnder_eq]; exact h

private theorem nearSide {s : Side} (he : 0 < ε) : ∀ᶠ t in sideFilter s, t ∈ sideInt s ε := by
  cases s
  · exact Ioo_mem_nhdsGT he
  · exact Ioo_mem_nhdsLT (neg_lt_zero.mpr he)

private theorem inD {s : Side} {t : ℝ} (h : t ∈ sideInt s ε) (d : ℝ) :
    d+t ∈ Dnbhd d ε := by
  cases s with
  | plus => exact Or.inr ⟨lt_add_of_pos_right _ h.1,add_lt_add_right h.2 _⟩
  | minus => exact Or.inl ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right h.1 _, add_lt_of_neg_right _ h.2⟩
section Structural
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}

private theorem keep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    μ.bind (fun a => (κ a).map (Prod.mk a)) = μ ⊗ₘ κ := by
  have hm : Measurable (fun a => (κ a).map (Prod.mk a)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  simp only [Measure.map_apply measurable_prodMk_left hs]

private def nz (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :=
  M.noise.comap (fun z => (d,z,u)) (by fun_prop)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) : IsMarkovKernel (nz M d u) := by
  unfold nz; infer_instance

private theorem duLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    M.lawDU d u = M.zGivenDU (d,u) ⊗ₘ nz M d u := keep (M.zGivenDU (d,u)) (nz M d u)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    IsProbabilityMeasure (M.lawDU d u) := by rw [duLaw]; infer_instance

private def du (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :=
  (M.zGivenDU.comap (fun u => (d,u)) (by fun_prop)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × Vec q => (d,p.2,p.1)) (by fun_prop))

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsMarkovKernel (du M d) := by
  unfold du; infer_instance

private theorem duApply (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    du M d u = M.lawDU d u := by
  rw [duLaw]
  ext s hs
  rw [du,Kernel.compProd_apply hs,Measure.compProd_apply hs]; rfl

private theorem dLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :
    M.lawD d = M.lawU d ⊗ₘ du M d := by
  rw [← keep,Model.lawD]
  congr 1
  funext u
  have hk : (fun z => (M.noise (d,z,u)).map fun η => (u,z,η)) =
      fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u) := by
    funext z; rw [Measure.map_map measurable_prodMk_left measurable_prodMk_left]; rfl
  rw [hk,duApply,duLaw]
  have hm : Measurable (fun z => (nz M d u z).map (Prod.mk z)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  have hm' : Measurable (fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u)) :=
    (Measure.measurable_map (Prod.mk u) measurable_prodMk_left).comp hm
  rw [Measure.bind_apply hs hm'.aemeasurable,
    Measure.map_apply measurable_prodMk_left hs,Measure.compProd_apply (measurable_prodMk_left hs)]
  simp only [Measure.map_apply measurable_prodMk_left hs,Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hs)]

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [dLaw]; infer_instance

private def observe (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ)
    (p : 𝒰 × Vec q × Hy × Hw × Ha) : Mark q :=
  (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)

private theorem sharpValue (hs : M.IsSharp ε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε) :
    ∀ z u η, M.A (M.dstar+t) z u η = (if s = Side.plus then 1 else 0) := by
  obtain ⟨a,ha⟩ := hs.1
  have he (d) : M.EA_D d = a d := by simp [Model.EA_D,Model.Aof,ha]
  intro z u η
  rw [ha,← he]
  cases s with
  | plus => exact (hs.2 t ht).2
  | minus =>
    change t ∈ Ioo (-ε) 0 at ht
    simpa using (hs.2 (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).1

private theorem obsMeas (hs : M.IsSharp ε) (d : ℝ) : Measurable (observe M d) := by
  obtain ⟨a,ha⟩ := hs.1
  unfold observe Model.Yof Model.Wof Model.Aof
  simp only [ha]
  exact ((M.measurable_Y (a d) d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
    (p.2.1,p.1,p.2.2.1)) by fun_prop)).prodMk (((M.measurable_W (a d) d).comp
      (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => (p.2.1,p.1,p.2.2.2.1)) by fun_prop)).prodMk
        (measurable_snd.fst.prodMk measurable_const))

private theorem pushW (hg : Generates M O) (hs : M.IsSharp ε) (d : ℝ) :
    M.lawW_D d = (O.obs d).map (fun y => y.2.1) := by
  have he : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [he,Measure.map_map (by fun_prop) (obsMeas hs d)]; rfl

private theorem intD {d : ℝ} {f : 𝒰 × Vec q × Hy × Hw × Ha → ℝ} (hi : Integrable f (M.lawD d)) :
    (∫ p, f p ∂M.lawD d) = ∫ u, ∫ y, f (u,y) ∂M.lawDU d u ∂M.lawU d := by
  rw [dLaw] at hi ⊢
  rw [Measure.integral_compProd hi]; simp only [duApply]

private theorem condSharp (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (u : 𝒰) :
    let d := M.dstar+t
    let a := if s = Side.plus then (1:ℝ) else 0
    M.EY_DU d u = M.EYr_DU a d u ∧
    ∀ᵐ z ∂M.zGivenDU (d,u),
      (∫ η, M.Yof d z u η ∂M.noise (d,z,u)) = M.EY_DU d u ∧
      (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ w, h w ∂M.lawW_DU d u := by
  let d := M.dstar+t
  let a := if s = Side.plus then (1:ℝ) else 0
  have ha : a ∈ ({0,1} : Set ℝ) := by unfold a; split <;> simp
  have hd := inD ht M.dstar
  have has := sharpValue hs _ _ ht
  have hz' : ∀ᵐ z ∂M.zGivenDU (d,u), z ∈ Zε := hz.2 _ hd u
  have hY (z) (h : z ∈ Zε) : M.Yof d z u =ᵐ[M.noise (d,z,u)] (fun η => M.Yr a d u η.1) := by
    unfold Model.Yof Model.Aof d; simp only [has]; exact h2.2.2.2.1 _ hd _ h _ a ha
  have hy : M.EY_DU d u = M.EYr_DU a d u := by
    apply integral_congr_ae
    rw [duLaw]
    apply Measure.ae_compProd_of_ae_ae
    · have hy' : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Yof d p.1 u p.2) := by
        unfold Model.Yof Model.Aof d; simp only [has]
        exact (M.measurable_Y a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.1)) by fun_prop)
      exact measurableSet_eq_fun hy' ((M.measurable_Yr a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (u,p.2.1)) by fun_prop))
    · filter_upwards [hz'] with z h using hY z h
  refine ⟨hy, ?_⟩
  obtain ⟨ν,hν⟩ := h2.2.1
  obtain ⟨W,hW,hWe⟩ := h2.2.2.2.2.1
  have hmeas : Measurable (fun e => h (W u e)) := hm.comp (hW.comp measurable_prodMk_left)
  have hw (z) (hZ : z ∈ Zε) : (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ e, h (W u e) ∂ν u := by
    rw [← hν d hd z hZ u,integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hWe d hd z hZ u a ha] with η hη
    unfold Model.Wof Model.Aof d; simp only [has]; exact congrArg h hη
  have hw' : (∫ w, h w ∂M.lawW_DU d u) = ∫ e, h (W u e) ∂ν u := by
    have hmw : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Wof d p.1 u p.2) := by
      unfold Model.Wof Model.Aof d; simp only [has]
      exact (M.measurable_W a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.2.1)) by fun_prop)
    have hi : Integrable (fun p : Vec q × Hy × Hw × Ha => h (M.Wof d p.1 u p.2)) (M.lawDU d u) :=
      (integrable_const C).mono' (hm.comp hmw).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
    rw [Model.lawW_DU,integral_map hmw.aemeasurable hm.aestronglyMeasurable]
    rw [duLaw] at hi ⊢
    rw [Measure.integral_compProd hi]
    apply Eq.trans _ (show (∫ _ : Vec q, (∫ e, h (W u e) ∂ν u) ∂M.zGivenDU (d,u)) = _ by simp)
    apply integral_congr_ae
    filter_upwards [hz'] with z hZ using hw z hZ
  filter_upwards [hz'] with z hZ
  refine ⟨?_, (hw z hZ).trans hw'.symm⟩
  rw [integral_congr_ae (hY z hZ),hy]
  have hj := h2.1 d hd z hZ u
  have hy' : Measurable (fun y : Hy × Ha => M.Yr a d u y.1) := (M.measurable_Yr a d).comp (show Measurable (fun y : Hy × Ha => (u,y.1)) by fun_prop)
  have heq := congrArg (fun μ => ∫ y : Hy × Ha, M.Yr a d u y.1 ∂μ) hj
  simp only [integral_map (by fun_prop : Measurable (fun η : Hy × Hw × Ha => (η.1,η.2.2))).aemeasurable
    hy'.aestronglyMeasurable, integral_map (by fun_prop : Measurable (fun p : Vec q × Hy × Hw × Ha =>
      (p.2.1,p.2.2.2))).aemeasurable hy'.aestronglyMeasurable] at heq
  exact heq

private theorem orth (hg : Generates M O) (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hbri : ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h w ∂M.lawW_DU (M.dstar+t) u)
    (a : ℝ) (v : Vec q) (he : ∀ᵐ w ∂M.lawW_D (M.dstar+t), h w = a + w ⬝ᵥ v)
    (r : Vec q → ℝ) (hr : Measurable r)
    (hi : Integrable (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (O.obs (M.dstar+t))) :
    O.condE (fun y => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (M.dstar+t) = 0 := by
  let d := M.dstar+t
  let F := fun y : Mark q => (y.1 - h y.2.1) * r y.2.2.1
  have hf : Measurable F := by unfold F; fun_prop
  rw [pushW hg hs] at he
  have he' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) he
  have heq : (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) =ᵐ[O.obs d] F := by
    filter_upwards [he'] with y hy; simp only [F,hy]
  have hi' : Integrable F (O.obs d) := hi.congr heq
  unfold Design.condE
  have hgen : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [integral_congr_ae heq,hgen,integral_map (obsMeas hs d).aemeasurable hf.aestronglyMeasurable]
  rw [hgen] at hi'
  have hif : Integrable (fun p => F (observe M d p)) (M.lawD d) := hi'.comp_measurable (obsMeas hs d)
  rw [intD (M := M) hif]
  rw [dLaw] at hif
  have hiau := ((Measure.integrable_compProd_iff hif.aestronglyMeasurable).mp hif).1
  suffices h0 : ∀ᵐ u ∂M.lawU d, (∫ p, F (observe M d (u,p)) ∂M.lawDU d u) = 0 by
    exact (integral_congr_ae h0).trans (integral_zero _ _)
  filter_upwards [hbri,hiau] with u hbridge hu
  change Integrable (fun p => F (observe M d (u,p))) (du M d u) at hu
  rw [duApply,duLaw] at hu
  rw [duLaw,Measure.integral_compProd hu]
  have hiaz := ((Measure.integrable_compProd_iff hu.aestronglyMeasurable).mp hu).1
  have hu' := (condSharp hs hz h2 s t ht h hm hb u).2
  refine Eq.trans ?_ (show (∫ _ : Vec q, (0:ℝ) ∂M.zGivenDU (d,u)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [hu',hiaz] with z hz' hzint
  change (∫ η, (M.Yof d z u η - h (M.Wof d z u η)) * r z ∂M.noise (d,z,u)) = 0
  by_cases hrz : r z = 0
  · simp [hrz]
  have hmW : Measurable (M.Wof d z u) := by
    unfold Model.Wof Model.Aof d; simp only [sharpValue hs s t ht]
    exact (M.measurable_W (if s = Side.plus then 1 else 0) d).comp
      (show Measurable (fun η : Hy × Hw × Ha => (z,u,η.2.1)) by fun_prop)
  have hwi : Integrable (fun η => h (M.Wof d z u η)) (M.noise (d,z,u)) :=
    (integrable_const C).mono' (hm.comp hmW).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have hyi : Integrable (M.Yof d z u) (M.noise (d,z,u)) := by
    change Integrable (fun η => (M.Yof d z u η - h (M.Wof d z u η)) * r z) (M.noise (d,z,u)) at hzint
    refine ((hzint.mul_const (r z)⁻¹).add hwi).congr (Eventually.of_forall fun η => ?_)
    simp [mul_inv_cancel_right₀ hrz]
  rw [integral_mul_const,integral_sub hyi hwi,hz'.1,hz'.2,hbridge,sub_self,zero_mul]

private theorem bridgeJump (hg : Generates M O) (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (hW : M.PlaceboOutcomeAtCutoff ε)
    (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hbri : ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h w ∂M.lawW_DU (M.dstar+t) u)
    (a : ℝ) (v : Vec q) (he : ∀ᵐ w ∂M.lawW_D (M.dstar+t), h w = a + w ⬝ᵥ v)
    (hi : ∀ j, Integrable (fun y : Mark q => y.2.1 j) (O.obs O.dstar)) :
    (∀ᵐ u ∂M.lawU M.dstar, |M.EYr_DU (if s = Side.plus then 1 else 0) (M.dstar+t) u| ≤ C) ∧
    (∫ u, M.EYr_DU (if s = Side.plus then 1 else 0) (M.dstar+t) u ∂M.lawU M.dstar) =
      a + (fun j => O.muW j 0) ⬝ᵥ v := by
  let d := M.dstar+t
  let b := if s = Side.plus then (1:ℝ) else 0
  have hw (x : ℝ) : Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Wof x p.2.1 p.1 p.2.2) :=
    (obsMeas hs x).snd.fst
  have hw' (x : ℝ) (u) : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Wof x p.1 u p.2) :=
    (hw x).comp measurable_prodMk_left
  have hd := inD ht M.dstar
  have hac := (h2.2.2.1 _ hd).2
  have heq : ∀ᵐ u ∂M.lawU M.dstar, M.EYr_DU b d u = ∫ w, h w ∂M.lawW_DU M.dstar u := by
    filter_upwards [hac.ae_le hbri,hW _ hd] with u h1 h2'
    rw [h2',← h1]; exact (condSharp hs hz h2 s t ht h hm hb u).1.symm
  have he' : ∀ᵐ w ∂M.lawW_D M.dstar, h w = a + w ⬝ᵥ v := by
    have hS : MeasurableSet {w | h w = a + w ⬝ᵥ v} := measurableSet_eq_fun hm (by unfold dotProduct; fun_prop)
    have hpc (x : ℝ) : (∀ᵐ w ∂M.lawW_D x, h w = a + w ⬝ᵥ v) ↔
        (∀ᵐ u ∂M.lawU x, ∀ᵐ w ∂M.lawW_DU x u, h w = a + w ⬝ᵥ v) := by
      rw [Model.lawW_D,ae_map_iff (hw x).aemeasurable hS,dLaw]
      refine Iff.trans (Measure.ae_compProd_iff (p := fun p : 𝒰 × Vec q × Hy × Hw × Ha => h (M.Wof x p.2.1 p.1 p.2.2) = a + M.Wof x p.2.1 p.1 p.2.2 ⬝ᵥ v) ((hw x) hS)) ?_
      simp only [duApply,Model.lawW_DU,ae_map_iff (hw' x _).aemeasurable hS]
    apply (hpc _).mpr
    filter_upwards [hac.ae_le ((hpc d).mp he),hW _ hd] with u h1 h2'
    rw [h2']; exact h1
  constructor
  · filter_upwards [heq] with u hu
    rw [hu, Model.lawW_DU,integral_map (hw' _ _).aemeasurable hm.aestronglyMeasurable]
    have hi' := (integrable_const (μ := M.lawDU M.dstar u) C).mono'
      (hm.comp (hw' M.dstar u)).abs.aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs,abs_abs]; exact hb _)
    exact abs_integral_le_integral_abs.trans ((integral_mono hi' (integrable_const C)
      (fun _ => hb _)).trans_eq (by simp))
  · have hi' : Integrable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => h (M.Wof M.dstar p.2.1 p.1 p.2.2))
        (M.lawD M.dstar) := (integrable_const C).mono' (hm.comp (hw _)).aestronglyMeasurable
          (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
    have hiE : (∫ u, M.EYr_DU b d u ∂M.lawU M.dstar) = ∫ w, h w ∂M.lawW_D M.dstar := by
      rw [integral_congr_ae heq,Model.lawW_D,integral_map (hw _).aemeasurable hm.aestronglyMeasurable,intD hi']
      apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      change (∫ w, h w ∂M.lawW_DU M.dstar u) = _
      rw [Model.lawW_DU,integral_map (hw' _ _).aemeasurable hm.aestronglyMeasurable]
    have hdot : Measurable (fun w : Vec q => a + w ⬝ᵥ v) := by unfold dotProduct; fun_prop
    rw [hiE,integral_congr_ae he',pushW hg hs,← hg.1,integral_map (by fun_prop) hdot.aestronglyMeasurable]
    have hwv (j) := (hi j).mul_const (v j)
    have hwv' := integrable_finsetSum Finset.univ fun j _ => hwv j
    unfold dotProduct
    rw [integral_add (integrable_const _) hwv',integral_finsetSum _ (fun j _ => hwv j)]
    simp only [integral_const,probReal_univ,one_smul,integral_mul_const,Design.muW,add_zero,Design.condE]


private theorem identSide (hg : Generates M O) (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (hW : M.PlaceboOutcomeAtCutoff ε) (h4 : M.Assumption4 ε)
    (s : Side) (h : ℝ → Vec q → ℝ) (hm : Measurable (fun p : ℝ × Vec q => h p.1 p.2))
    {C : ℝ} (hb : ∀ t ∈ sideInt s ε, ∀ w, |h t w| ≤ C)
    (g : ℝ → ℝ) (v : Vec q) (he : 0 < ε)
    (hbri : ∀ t ∈ sideInt s ε, ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h t w ∂M.lawW_DU (M.dstar+t) u)
    (heq : ∀ t ∈ sideInt s ε, ∀ᵐ w ∂M.lawW_D (M.dstar+t), h t w = g t + w ⬝ᵥ v)
    (hi : ∀ j, Integrable (fun y : Mark q => y.2.1 j) (O.obs O.dstar))
    (hmi : O.MeansIntegrable ε) (hl : O.MeanLimits) :
    let b := if s = Side.plus then (1:ℝ) else 0
    Integrable (M.EYr_DU b M.dstar) (M.lawU M.dstar) ∧
    (∫ u, M.EYr_DU b M.dstar u ∂M.lawU M.dstar) = gDer s g 0 + (fun j => O.muW j 0) ⬝ᵥ v := by
  let a := sideLim s O.muY - O.muW0 s ⬝ᵥ v
  let b := if s = Side.plus then (1:ℝ) else 0
  have hb' : b ∈ ({0,1} : Set ℝ) := by unfold b; split <;> simp
  have hm' t : Measurable (h t) := hm.comp measurable_prodMk_left
  have hg0 : Tendsto g (sideFilter s) (𝓝 a) := by
    have hlim : Tendsto (fun t => O.muY t - ∑ j, O.muW j t * v j) (sideFilter s) (𝓝 a) :=
      (oneSide (hl s).2.1).sub (tendsto_finsetSum _ fun j _ => (oneSide ((hl s).2.2.1 j)).mul_const (v j))
    refine hlim.congr' ?_
    filter_upwards [nearSide he] with t ht
    have hd := hmi _ (inD ht _)
    have hw (j) := (hd.2.1 j).mul_const (v j)
    have hw' := integrable_finsetSum Finset.univ fun j _ => hw j
    have hor := orth hg hs hz h2 s t ht _ (hm' t) (hb t ht) (hbri t ht) _ v (heq t ht)
      (fun _ => 1) measurable_const (by
        rw [← hg.1]; simp only [mul_one,dotProduct]; exact hd.1.sub ((integrable_const _).add hw'))
    rw [← hg.1] at hor
    simp only [mul_one,Design.condE,dotProduct] at hor
    have hw'' : Integrable (fun y : Mark q => g t + ∑ j, y.2.1 j * v j) (O.obs (O.dstar+t)) :=
      (integrable_const _).add hw'
    rw [integral_sub hd.1 hw'',integral_add (integrable_const _) hw',
      integral_finsetSum _ (fun j _ => hw j)] at hor
    simp only [integral_mul_const,integral_const,probReal_univ,one_smul] at hor
    simp only [Design.muY,Design.muW,Design.condE]; linarith
  have hgd : gDer s g 0 = a := by
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    rw [gDer, iteratedDeriv_zero, sideLim]; exact hg0.limUnder_eq
  have hx (t : ℝ) (ht : t ∈ sideInt s ε) := bridgeJump hg hs hz h2 hW s t ht _ (hm' t) (hb t ht)
    (hbri t ht) (g t) v (heq t ht) hi
  have hy (d : ℝ) : Measurable (M.EYr_DU b d) := by
    have hm0 : Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Yr b d p.1 p.2.2.1) :=
      (M.measurable_Yr b d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => (p.1,p.2.2.1)) by fun_prop)
    have h0 := (hm0.stronglyMeasurable.integral_kernel_prod_right' (κ := du M d)).measurable
    simp only [duApply] at h0; exact h0
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  have : (sideFilter s).IsCountablyGenerated := by cases s <;> unfold sideFilter <;> infer_instance
  obtain ⟨x,hx'⟩ := Filter.exists_seq_tendsto (sideFilter s)
  have hxt := hx'.eventually (nearSide he)
  have hx0 : Tendsto (fun n => M.dstar + x n) atTop (𝓝[Dnbhd M.dstar ε ∪ {M.dstar}] M.dstar) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [sideBase] at hx'; simpa using (tendsto_nhdsWithin_iff.mp hx').1.const_add M.dstar
    · filter_upwards [hxt] with n hn using Or.inl (inD hn _)
  have hct (u) : Tendsto (fun n => M.EYr_DU b (M.dstar+x n) u) atTop (𝓝 (M.EYr_DU b M.dstar u)) :=
    (h4.1 b hb' u _ (Or.inr rfl)).tendsto.comp hx0
  have hint : Integrable (M.EYr_DU b M.dstar) (M.lawU M.dstar) := by
    refine (integrable_const C).mono' (hy _).aestronglyMeasurable ?_
    have hbound : ∀ᵐ u ∂M.lawU M.dstar, ∀ n, x n ∈ sideInt s ε → |M.EYr_DU b (M.dstar+x n) u| ≤ C := by
      refine ae_all_iff.mpr fun n => ?_
      by_cases hn : x n ∈ sideInt s ε
      · filter_upwards [(hx _ hn).1] with u hu _ using hu
      · simp [hn]
    filter_upwards [hbound] with u hu
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hct u).abs (hxt.mono fun n hn => hu n hn)
  refine ⟨hint, ?_⟩
  have htend : Tendsto (fun n => ∫ u, M.EYr_DU b (M.dstar+x n) u ∂M.lawU M.dstar)
      atTop (𝓝 (∫ u, M.EYr_DU b M.dstar u ∂M.lawU M.dstar)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun _ => (hy _).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall hct)
    filter_upwards [hxt] with n hn
    simp only [Real.norm_eq_abs]; exact (hx _ hn).1
  have hfinal := (hg0.comp hx').add_const ((fun j => O.muW j 0) ⬝ᵥ v)
  rw [hgd]
  exact tendsto_nhds_unique htend (hfinal.congr' (hxt.mono fun n hn => (hx _ hn).2.symm))

end Structural

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hsharp : M.IsSharp ε) (hW : M.PlaceboOutcomeAtCutoff ε) :
    O.tauPdd g γ = M.tau0 := by
  obtain ⟨hp, hm, hbp, hbm, heq1⟩ := hc.a5
  have hgen := hc.gen
  have hε := hc.eps_pos
  obtain ⟨Cp,hCp⟩ := hbp.2.1
  obtain ⟨Cm,hCm⟩ := hbm.2.1
  have hP := identSide hgen hsharp hc.support hc.a2 hW hc.a4 Side.plus hp hbp.1 (C := Cp) hCp
    (g Side.plus) (γ Side.plus) hε (by
      intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using hbp.2.2 _ hd) (by
      intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using heq1.1 _ hd) (fun j => (hcut j).1) hc.meansIntegrable hc.meanLimits
  have hM := identSide hgen hsharp hc.support hc.a2 hW hc.a4 Side.minus hm hbm.1 (C := Cm) hCm
    (g Side.minus) (γ Side.minus) hε (by
      intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε := ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using hbm.2.2 _ hd) (by
      intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε := ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using heq1.2 _ hd) (fun j => (hcut j).1) hc.meansIntegrable hc.meanLimits
  simp only [if_true,reduceCtorEq,if_false] at hP hM
  have h4 := hc.a4
  rw [Model.tau0,intD h4.2.2]
  have he (u) : (∫ p : Vec q × Hy × Hw × Ha, M.Yr 1 M.dstar u p.2.1 - M.Yr 0 M.dstar u p.2.1 ∂M.lawDU M.dstar u) =
      M.EYr_DU 1 M.dstar u - M.EYr_DU 0 M.dstar u :=
    integral_sub (h4.2.1 _ (by simp) _ (Or.inr rfl) u) (h4.2.1 _ (by simp) _ (Or.inr rfl) u)
  simp only [he]
  rw [integral_sub hP.1 hM.1,hP.2,hM.2]
  have hw : (fun j => O.muW j 0) = O.muW0 Side.plus := funext fun j => (hcut j).2.limUnder_eq.symm
  rw [hw, Design.tauPdd]

