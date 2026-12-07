-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:50:07.242477+00:00
-- url     : https://prove2.me/submissions/05c23be4-35ee-4675-901b-5f68c5abaa39

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_5b.hex_ee.Thm_Kyprianou_Ch10_LampertiRepair_actual_driver_pair_for_reverse_lamperti
import Theorems.hex_c7.hex_25.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_unstopped_splice_law
import Theorems.hex_85.hex_f5.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_strict_law_from_splice
import Theorems.hex_29.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_population_absorption_for_source

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) :
    ∃ (Λ : Type) (m : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := m
      ∃ (X : Levy.PositiveJumpPaths Λ) (ζ : Λ → Mass),
        Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        ∀ x : Time, 0 < x →
          (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
            (X.law (x : ℝ)).map (fun w t => encodeKilled
              (Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w)) := by
  obtain ⟨Ξ,m,D,Q,X,hQ,hn,hD,hRaw,hKill,hXP,hXR,hX,hXJ,hXI,hExp,hK0,hReg⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_driver_pair_for_reverse_lamperti T
  letI : MeasurableSpace Ξ := m
  letI : IsProbabilityMeasure Q := hQ
  letI : Nonempty Ξ := hn
  let ζ : Ξ × Mass → Mass := Prod.snd
  refine ⟨Ξ × Mass,inferInstance,X,ζ,measurable_snd,hX,hXI,hExp,?_,?_⟩
  · intro x _ a
    rw [hXP]
    letI := D.probability (x : ℝ)
    change ((D.law (x : ℝ)).prod Q) {p : Ξ × Mass | (a : Mass) < p.2} = _
    rw [show {p : Ξ × Mass | (a : Mass) < p.2} = univ ×ˢ {z | (a : Mass) < z} from by
      ext p; simp, Measure.prod_prod,measure_univ,one_mul]
    exact hKill a
  · intro x hx
    obtain ⟨V,L,L₀,Z,hV,hW,hCl,hPre,hPost,hOriginal,hLaw⟩ :=
      Kyprianou.Ch10.LampertiRepair.actual_source_reverse_unstopped_splice_law Y hB hM hY T hID X hX hXJ ζ measurable_snd
        hExp hXI hK0 D hD Q id measurable_id hKill hRaw x hx
    have hC : StageDPathwise.HasAlmostSureCadlag Y :=
      ⟨fun z => (hY z).mono (fun _ hw => hw.1),fun z => (hY z).mono (fun _ hw => hw.2)⟩
    have hAbs := (Kyprianou.Ch10.LampertiRepair.population_absorption_for_source Y hB hM hC T hID x).mono
      (fun _ h a b hab => (h a b hab).1)
    let G (p : Ξ × Mass) (t : Time) := encodeKilled
      (Killing.atLifetime D.path (fun (_ : Ξ) => id p.2) t p.1)
    have hG : G = fun p (t : Time) => if (t : Mass) < id p.2 then (D.path t p.1,0) else (0,1) := by
      funext p t
      by_cases hh : (t : Mass) < p.2 <;> simp [G,Killing.atLifetime,encodeKilled,hh]
    have hLaw' := hLaw
    rw [← hG] at hLaw'
    have h := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_strict_law_from_splice Y x hx hAbs X hX ζ measurable_snd
      T.killing hK0 D hD Q id measurable_id (hReg (x : ℝ)) V L L₀ Z hV hCl hPre hPost
        (hOriginal.mono (fun _ hw => hw.1))
        (measurable_pi_lambda _ (fun t => hW.comp (measurable_const.prodMk measurable_id))) hLaw'
    rw [hXP]
    convert h using 1
    congr 1
    funext w t
    have e : Levy.firstStrictNegative X.path w = Levy.firstStrictNegative D.path w.1 := by
      unfold Levy.firstStrictNegative
      simp only [hXR]
    simp only [Killing.atLifetime,Killing.firstLifetime,e,ζ,hXR,id_eq]
