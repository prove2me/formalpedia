-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:23:06.517596+00:00
-- url     : https://prove2.me/submissions/240658c9-3d7a-4dbc-8753-000fbec59ba6

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PDDC
open PlaceboDiscontinuity

lemma map_bind' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {m : Measure α} {f : α → Measure β} (hf : AEMeasurable f m) {g : β → γ} (hg : Measurable g) :
    (m.bind f).map g = m.bind (fun a => (f a).map g) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.bind_apply (hg hs) hf,
    Measure.bind_apply (f := fun a => (f a).map g) hs
      ((Measure.measurable_map g hg).comp_aemeasurable hf)]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hg hs]

variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)

/-- the kernel `u ↦ P((Z, η) | D = d, U = u)` -/
noncomputable def kDU (d : ℝ) : Kernel 𝒰 (𝒵 × (Hy × Hw × Ha)) :=
  (M.zGivenDU.comap (fun u => (d, u)) (measurable_const.prodMk measurable_id)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × 𝒵 => (d, p.2, p.1)) (by fun_prop))

instance kDU_markov (d : ℝ) : IsMarkovKernel (kDU M d) := by unfold kDU; infer_instance

/-- the kernel `z ↦ P((Z, η) | ...)` at fixed `d, u` -/
lemma aemeas_noise_pair (d : ℝ) (u : 𝒰) (m : Measure 𝒵) :
    AEMeasurable (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) m := by
  have : (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) =
      ⇑(Kernel.id ×ₖ M.noise.comap (fun z : 𝒵 => (d, z, u)) (by fun_prop)) := by
    funext z
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply]
  rw [this]
  exact (Kernel.measurable _).aemeasurable

lemma kDU_apply (d : ℝ) (u : 𝒰) : kDU M d u = M.lawDU d u := by
  ext s hs
  rw [kDU, Kernel.compProd_apply hs, Model.lawDU, Measure.bind_apply hs (aemeas_noise_pair M d u _)]
  simp only [Kernel.comap_apply]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply (by fun_prop) hs]

instance lawDU_prob (d : ℝ) (u : 𝒰) : IsProbabilityMeasure (M.lawDU d u) := by
  rw [← kDU_apply]; infer_instance

lemma lawD_eq (d : ℝ) : M.lawD d = M.lawU d ⊗ₘ kDU M d := by
  rw [Measure.compProd_eq_comp_prod, Model.lawD]
  unfold Measure.bind
  congr 2
  funext u
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, kDU_apply, Model.lawDU,
    map_bind' (aemeas_noise_pair M d u _) (by fun_prop)]
  congr 2
  funext z
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance lawD_prob (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [lawD_eq]; infer_instance

/-! measurability of the observed maps -/

lemma Yof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Yof d z u η = if M.Aof d z u η = 1 then M.Y 1 d z u η.1 else M.Y 0 d z u η.1 := by
  unfold Model.Yof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]

lemma Wof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Wof d z u η = if M.Aof d z u η = 1 then M.W 1 d z u η.2.1 else M.W 0 d z u η.2.1 := by
  unfold Model.Wof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]

lemma meas_Aof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2) :=
  (M.measurable_A d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.2)) by fun_prop)

lemma meas_Yof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Yof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_Y 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have h0 := (M.measurable_Y 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Yof_eq]; rfl

lemma meas_Wof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Wof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_W 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have h0 := (M.measurable_W 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Wof_eq]; rfl

lemma meas_Wof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Wof d p.1 u p.2) :=
  (meas_Wof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)


lemma ae_lawDU {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) {P : 𝒵 × (Hy × Hw × Ha) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ z ∈ Zε, ∀ᵐ η ∂(M.noise (d, z, u)), P (z, η)) :
    ∀ᵐ p ∂(M.lawDU d u), P p := by
  rw [← kDU_apply, kDU]
  refine Kernel.ae_compProd_of_ae_ae hP ?_
  simp only [Kernel.comap_apply]
  have hz : ∀ᵐ z ∂(M.zGivenDU (d, u)), z ∈ Zε := by
    rw [ae_iff]; exact hZ.2 d hd u
  filter_upwards [hz] with z hz
  exact h z hz

lemma meas_Yr_u (a d : ℝ) (u : 𝒰) : Measurable (fun y : Hy => M.Yr a d u y) :=
  (M.measurable_Yr a d).comp (show Measurable (fun y : Hy => (u, y)) by fun_prop)

lemma meas_Yof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yof d p.1 u p.2) :=
  (meas_Yof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)

lemma meas_Aof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Aof d p.1 u p.2) :=
  (meas_Aof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)



/-- the treatment/outcome pair as a function of `(η_y, η_a)` under C.2 exclusion -/
noncomputable def Gm (Ar : ℝ → 𝒰 → Ha → ℝ) (d : ℝ) (u : 𝒰) (q : Hy × Ha) : ℝ × ℝ :=
  ((if Ar d u q.2 = 1 then 1 else 0),
    (if Ar d u q.2 = 1 then 1 else 0) * M.Yr 1 d u q.1 +
      (1 - (if Ar d u q.2 = 1 then 1 else 0)) * M.Yr 0 d u q.1)

lemma meas_Gm (Ar : ℝ → 𝒰 → Ha → ℝ) (hAr : ∀ d, Measurable (fun p : 𝒰 × Ha => Ar d p.1 p.2))
    (d : ℝ) (u : 𝒰) : Measurable (Gm M Ar d u) := by
  classical
  have hA : Measurable (fun a : Ha => Ar d u a) :=
    (hAr d).comp (show Measurable (fun a : Ha => (u, a)) by fun_prop)
  have hc : Measurable (fun q : Hy × Ha => if Ar d u q.2 = 1 then (1:ℝ) else 0) :=
    Measurable.ite ((hA.comp measurable_snd) (measurableSet_singleton 1)) measurable_const
      measurable_const
  have h1 : Measurable (fun q : Hy × Ha => M.Yr 1 d u q.1) :=
    (meas_Yr_u M 1 d u).comp measurable_fst
  have h0 : Measurable (fun q : Hy × Ha => M.Yr 0 d u q.1) :=
    (meas_Yr_u M 0 d u).comp measurable_fst
  exact hc.prodMk ((hc.mul h1).add ((measurable_const.sub hc).mul h0))

lemma ae_Gm {ε : ℝ} {Zε : Set 𝒵} (hC2 : M.AssumptionC2 ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰) :
    ∀ᵐ η ∂(M.noise (d, z, u)), (M.Aof d z u η, M.Yof d z u η) =
      Gm M hC2.2.2.2.2.2.choose d u (η.1, η.2.2) := by
  obtain ⟨_, hAex⟩ := hC2.2.2.2.2.2.choose_spec
  filter_upwards [hC2.2.2.2.1 d hd z hz u 1 (by simp), hC2.2.2.2.1 d hd z hz u 0 (by simp),
    hAex d hd z hz u] with η e1 e0 eA
  unfold Gm Model.Yof Model.Aof
  rw [← eA]
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [h, e1, e0]

end PDDC

open PlaceboDiscontinuity

theorem solution {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hC2 : M.AssumptionC2 ε Zε) :
    M.AYIndepZ ε Zε ∧ M.WIndepDZ ε Zε := by
  constructor
  · intro d hd z hz u
    set Ar := hC2.2.2.2.2.2.choose
    have hAr := hC2.2.2.2.2.2.choose_spec.1
    have hG := PDDC.meas_Gm M Ar hAr d u
    have hpr : Measurable (fun η : Hy × Hw × Ha => (η.1, η.2.2)) := by fun_prop
    have hpr2 : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.2.2.2)) := by fun_prop
    unfold Model.lawAY_DZU Model.lawAY_DU
    rw [Measure.map_congr (PDDC.ae_Gm M hC2 hd hz u)]
    rw [show (fun η : Hy × Hw × Ha => PDDC.Gm M Ar d u (η.1, η.2.2)) =
        PDDC.Gm M Ar d u ∘ (fun η : Hy × Hw × Ha => (η.1, η.2.2)) from rfl,
      ← Measure.map_map hG hpr, hC2.1 d hd z hz u, Measure.map_map hG hpr2]
    refine (Measure.map_congr ?_).symm
    refine PDDC.ae_lawDU M hZ hd u ?_ (fun z' hz' => ?_)
    · exact measurableSet_eq_fun
        ((PDDC.meas_Aof_u M d u).prodMk (PDDC.meas_Yof_u M d u)) (hG.comp hpr2)
    · exact PDDC.ae_Gm M hC2 hd hz' u
  · obtain ⟨ν, hν⟩ := hC2.2.1
    obtain ⟨Wr, hWr, hWex⟩ := hC2.2.2.2.2.1
    refine ⟨fun u => (ν u).map (Wr u), fun d hd z hz u => ?_⟩
    have hWu : Measurable (Wr u) := hWr.comp (show Measurable (fun w : Hw => (u, w)) by fun_prop)
    unfold Model.lawW_DZU
    have hae : ∀ᵐ η ∂(M.noise (d, z, u)), M.Wof d z u η = Wr u η.2.1 := by
      filter_upwards [hWex d hd z hz u 1 (by simp), hWex d hd z hz u 0 (by simp)] with η e1 e0
      unfold Model.Wof Model.Aof
      rcases M.A_binary d z u η.2.2 with h | h <;> simp [h, e1, e0]
    rw [Measure.map_congr hae]
    show _ = (ν u).map (Wr u)
    rw [← hν d hd z hz u,
      Measure.map_map hWu (show Measurable (fun η : Hy × Hw × Ha => η.2.1) by fun_prop)]
    rfl
