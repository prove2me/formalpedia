-- Prove2me | solution 1 for GlobalTheory.T.eventually_definiteSpaces_standard_and_large
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:10.863461+00:00
-- url     : https://prove2.me/submissions/79970dbe-7e6e-4236-a018-4d663d43f8b5

import Mathlib
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_10.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreAt
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_df.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLargeStatement
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_Mem_HostFrames_SignFrame_gram_eq
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Mem_HostFrames_diagSpaces_of_over
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_Mem_HostFrames_ev_of_large
import Theorems.hex_17.hex_2e.Thm_GlobalTheory_Mem_HostFrames_first_node_over
import Theorems.hex_4c.hex_0b.Thm_GlobalTheory_Mem_HostFrames_frames_of_over
import Theorems.hex_12.hex_0b.Thm_GlobalTheory_Mem_HostFrames_hostHyp_of_gaps
import Theorems.hex_06.hex_6b.Thm_GlobalTheory_Mem_HostFrames_log_add_rpow_le
import Theorems.hex_04.hex_91.Thm_GlobalTheory_Mem_HostFrames_size_le
import Theorems.hex_8e.hex_e9.Thm_GlobalTheory_Mem_HostFrames_stdLat_diag
import Theorems.hex_05.hex_17.Thm_GlobalTheory_Mem_HostFrames_val_of_over
import Theorems.hex_b5.hex_19.Thm_GlobalTheory_Mem_Top_V4_TwoPass_ev_mono
import Theorems.hex_d4.hex_5b.Thm_GlobalTheory_StdFrameCounterexample_vstd_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem thin_size (eps : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) : ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks),
    s.eps = eps → x0 ≤ s.x → RankVal s R → 100 * (R.r : ℝ) ^ 4 + 1 ≤ s.w'' R.n := by
  obtain ⟨x1, h1⟩ := rank_basic_bounds eps he he'
  obtain ⟨x2, h2⟩ := log_add_rpow_le eps he
  refine ⟨max (max x1 x2) 202, fun s R hs hx hR => ?_⟩
  have hx1 : x1 ≤ s.x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : x2 ≤ s.x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 202 ≤ s.x := (le_max_right _ _).trans hx
  obtain ⟨-, -, hr, -⟩ := h1 s R hs hx1 hR
  have hl := h2 s.x hx2
  have hx0 : 0 < s.x := by linarith
  have hxone : 1 ≤ s.x := by linarith
  obtain ⟨⟨n1, n2⟩, -⟩ := hR
  have hn1 : 1 ≤ (R.n : ℝ) := (Real.one_le_rpow hxone (by rw [hs]; positivity)).trans n1
  have hn3 : (R.n : ℝ) ≤ 2 * s.x ^ 3 := by
    refine n2.trans ?_
    have : s.x ^ (2 + 8 * s.eps) ≤ s.x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone (by rw [hs]; linarith)
    rw [Real.rpow_ofNat] at this
    linarith
  have hr4 : (R.r : ℝ) ^ 4 ≤ s.x ^ 20 := by
    have := pow_le_pow_left₀ (by positivity) hr 4
    calc (R.r : ℝ) ^ 4 ≤ (s.x ^ 5) ^ 4 := by exact_mod_cast this
      _ = s.x ^ 20 := by ring
  have hw : s.w'' R.n = Real.exp (s.L - s.x ^ (s.eps / 3)) / R.n := by
    simp only [Scale.w'', Scale.b', Scale.a, Scale.b, Scale.X', Real.exp_sub]
    field_simp
  have hexp : s.x ^ 24 ≤ Real.exp (s.L - s.x ^ (s.eps / 3)) := by
    have : Real.log (s.x ^ 24) ≤ s.L - s.x ^ (s.eps / 3) := by
      rw [Real.log_pow, Scale.L, hs]; push_cast; linarith
    calc s.x ^ 24 = Real.exp (Real.log (s.x ^ 24)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  rw [hw, le_div_iff₀ (by linarith)]
  have a1 : 1 ≤ s.x ^ 20 := one_le_pow₀ hxone
  have a2 : 100 * (R.r : ℝ) ^ 4 + 1 ≤ 101 * s.x ^ 20 := by linarith
  calc (100 * (R.r : ℝ) ^ 4 + 1) * R.n ≤ (101 * s.x ^ 20) * (2 * s.x ^ 3) :=
        mul_le_mul a2 hn3 (by linarith) (by positivity)
    _ = 202 * s.x ^ 23 := by ring
    _ ≤ s.x * s.x ^ 23 := by gcongr
    _ = s.x ^ 24 := by ring
    _ ≤ _ := hexp
end GlobalTheory.Mem.HostFrames
end
end
section
noncomputable section
namespace GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem hostHyp_frames_ev : Ev fun K => ∀ X : Stages, K.Over X.B.toPre →
    HostHyp X.toD7 ∧ X.toD7.host.F = maximalRealSubfield X.toD7.host.E ∧
    (∀ i, IsFDiag (Wc X.toD7 i) ∧ IsFDiag (Vc X.toD7 i)) ∧ (∀ i, (Vc X.toD7 i).IsPosDef) ∧
    (∀ j, Formalism.IndefR.Seed.FrmC.StdLat (X.toD7.sp.Y j) ∧ Formalism.IndefR.Seed.FrmC.StdLat (X.toD7.sp.V j) ∧
      (1 ≤ j → j ≤ X.toD7.R.m → Formalism.IndefR.Seed.FrmC.StdLat (X.toD7.sp.W j))) ∧
    Formalism.IndefR.Seed.FrmC.StdLat X.toD7.sp.X' ∧
    (∀ i, (∀ a b, (Vc X.toD7 i).hT ((Vc X.toD7 i).frame a) ((Vc X.toD7 i).frame b) = if a = b then 1 else 0) ∧
      (Vc X.toD7 i).L0 = Submodule.span (𝓞 X.toD7.host.E) (Set.range (Vc X.toD7 i).frame)) ∧
    ((∀ a b, X.toD7.sp.X'.hT (X.toD7.sp.X'.frame a) (X.toD7.sp.X'.frame b) = if a = b then 1 else 0) ∧
      X.toD7.sp.X'.L0 = Submodule.span (𝓞 X.toD7.host.E) (Set.range X.toD7.sp.X'.frame)) := by
  refine ev_of_large _ fun eps he he' => ?_
  obtain ⟨x0, h0⟩ := size_le eps 256 4 he he'
  obtain ⟨x1, h1⟩ := thin_size eps he he'
  refine ⟨402 * (4 : ℕ) + 2, max x0 x1, fun K k3 kD kh kx X hX => ?_⟩
  have kx0 : x0 ≤ K.s.x := (le_max_left _ _).trans kx
  have kx1 : x1 ≤ K.s.x := (le_max_right _ _).trans kx
  obtain ⟨hR, bT, hH⟩ := val_of_over hX
  have hL : 1 ≤ K.s.L := Real.one_le_rpow K.s.one_lt_alt.le K.s.eps_pos.le
  have big : ∀ y : ℝ, 402 * ((4 : ℕ) : ℝ) + 2 ≤ y →
      256 * ((X.toD7.R.N X.toD7.R.m : ℕ) : ℝ) ^ 4 ≤ (⌈K.s.x ^ y⌉₊ : ℝ) := by
    intro y hy
    have := h0 K.s X.B.R y k3 kx0 hR hy
    have pN : (0 : ℝ) ≤ ((X.toD7.R.N X.toD7.R.m : ℕ) : ℝ) ^ 4 := by positivity
    refine le_trans ?_ this
    show 256 * ((X.B.R.N X.B.R.m : ℕ) : ℝ) ^ 4 ≤ _
    have pN' : (0 : ℝ) ≤ ((X.B.R.N X.B.R.m : ℕ) : ℝ) ^ 4 := pN
    nlinarith
  have hthin := h1 K.s K.P.R k3 kx1 K.ok.rank
  have hyp : HostHyp X.toD7 := by
    refine hostHyp_of_gaps X.toD7 ⌈K.s.x ^ K.ch⌉₊ (Delv K.s K.cD) (big _ kh) (big _ kD) (fun u τ => ?_)
      (fun u τ hm => first_node_over hX hthin u τ hm)
    obtain ⟨hv, -, ⟨b1, hb, -⟩, -⟩ := hH u
    refine ⟨fun j => ?_, fun j hj => ?_, hv τ⟩
    · have := (hb τ j).2
      show (X.B.hcW u τ).e j - (X.B.hcW u τ).b j = _
      rw [this]
      simp only [h0v]; push_cast; ring
    · have e1 := (hb τ j).2
      have e2 := (hb τ j).1
      have e3 := (hb τ ⟨j.1 + 1, hj⟩).1
      refine (congrArg₂ (· - ·) e3 (e1.trans (congrArg (· + _) e2))).trans ?_
      simp only [h0v]; push_cast; ring
  have hd : DiagSpaces X.toD7.sp := diagSpaces_of_over hX
  obtain ⟨hF, hWV, hP, -, -, hVf, hXf⟩ := frames_of_over K X hX
  obtain ⟨hst, hstX⟩ := stdLat_diag hd
  have fd : ∀ V : HSp X.toD7, SignFrame V → IsFDiag V := fun V hV => by
    obtain ⟨d, -, h⟩ := hV.gram_eq X.toD7.host.F
    exact ⟨d, h⟩
  exact ⟨hyp, hF, fun i => ⟨fd _ (hWV i).1, fd _ (hWV i).2⟩, hP, hst, hstX, hVf, hXf⟩
end GlobalTheory.Mem.HostFrames
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.StdSize
theorem vstd_size_ev : Top.Ev fun K => ∀ X : Stages, K.Over X.B.toPre →
    (∀ i, Formalism.IndefR.FWT.VStd X.toD7 i) ∧ 8 * X.toD7.R.f * X.toD7.R.r + 4 ≤ X.toD7.R.nV := by
  refine GlobalTheory.Mem.Top.V4.TwoPass.ev_mono ?_ GlobalTheory.Mem.HostFrames.hostHyp_frames_ev
  intro K hK X hX
  obtain ⟨-, -, -, -, -, -, hVf, -⟩ := hK X hX
  obtain ⟨hR, -⟩ := GlobalTheory.Mem.HostFrames.val_of_over hX
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hVf i
    rw [GlobalTheory.StdFrameCounterexample.vstd_iff]
    refine ⟨Matrix.ext fun a b => ?_, fun x => ?_⟩
    · rw [HSpace.gram, h1, Matrix.one_apply]
    · rw [h2, Module.Basis.mem_span_iff_repr_mem, Module.Basis.repr_sum_self]
      refine forall_congr' fun a => ?_
      constructor
      · rintro ⟨y, hy⟩
        rw [← hy]; exact y.2
      · intro h
        exact ⟨⟨x a, h⟩, rfl⟩
  · have h4 := hR.2.2.2
    show 8 * X.B.R.f * X.B.R.r + 4 ≤ X.B.R.r + X.B.R.t
    omega
end GlobalTheory.Mem.StdSize
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : Top.Ev fun K => ∀ X : Stages, K.Over X.B.toPre → (∀ i, Formalism.IndefR.FWT.VStd X.toD7 i) ∧ 8 * X.toD7.R.f * X.toD7.R.r + 4 ≤ X.toD7.R.nV := by
  first | exact @GlobalTheory.Mem.StdSize.vstd_size_ev | exact GlobalTheory.Mem.StdSize.vstd_size_ev | (intros; apply GlobalTheory.Mem.StdSize.vstd_size_ev <;> assumption)
