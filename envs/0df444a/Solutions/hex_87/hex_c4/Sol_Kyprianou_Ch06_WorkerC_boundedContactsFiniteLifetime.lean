-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.boundedContactsFiniteLifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:33:28.666587+00:00
-- url     : https://prove2.me/submissions/46a70515-ff83-4ec7-8f0e-5ffa137890cb

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} (X : NNReal → Ω → Real)
    (L : NNReal → Ω → NNReal) (w : Ω) (b : NNReal)
    (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w)
    (hc : MaximumContactTimes X w ⊆ Iic b) :
    (∀ t ≥ b, L t w = L b w) ∧
      sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) =
        (L b w : WithTop NNReal) := by
  obtain ⟨f,hf,hsupp⟩ := hs
  let μ := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac (0 : NNReal)
  have hb : μ.support ⊆ Iic b := by
    change (f.measure + ENNReal.ofReal (L 0 w : Real) •
      Measure.dirac (0 : NNReal)).support ⊆ _
    rw [hsupp]
    exact closure_minimal hc isClosed_Iic
  have hconst (t : NNReal) (ht : b ≤ t) : L t w = L b w := by
    have hnull : μ (Ioc b t) = 0 := by
      apply le_antisymm _ bot_le
      calc
        μ (Ioc b t) ≤ μ μ.supportᶜ :=
          measure_mono (fun u hu hus => (not_le_of_gt hu.1) (hb hus))
        _ = 0 := Measure.measure_compl_support
    have hfnull : f.measure (Ioc b t) = 0 := by
      apply le_antisymm _ bot_le
      calc
        f.measure (Ioc b t) ≤ μ (Ioc b t) := by
          change f.measure (Ioc b t) ≤ (f.measure + _) (Ioc b t)
          rw [Measure.add_apply]
          exact le_self_add
        _ = 0 := hnull
    rw [StieltjesFunction.measure_Ioc,hf,hf] at hfnull
    exact le_antisymm (by exact_mod_cast sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hfnull)) (hm ht)
  refine ⟨hconst,le_antisymm ?_ (le_sSup ⟨b,mem_univ b,rfl⟩)⟩
  apply sSup_le
  rintro _ ⟨t,_,rfl⟩
  exact WithTop.coe_le_coe.mpr (show L t w ≤ L b w from
    if h : t ≤ b then hm h else (hconst t (le_of_not_ge h)).le)
