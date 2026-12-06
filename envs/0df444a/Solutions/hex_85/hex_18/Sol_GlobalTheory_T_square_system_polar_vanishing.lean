-- Prove2me | solution 1 for GlobalTheory.T.square_system_polar_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:18.410093+00:00
-- url     : https://prove2.me/submissions/983cfc48-c167-4221-902f-c038226a8b41

import Mathlib
import Definitions.hex_f2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishing
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_32.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishingStatement
import Theorems.hex_cc.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isC2At_of_isPotential
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_fromBase_comb
import Theorems.hex_04.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_isPotential_sumPot
import Theorems.hex_e7.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_mIntegrable_gT
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_cons_sub
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_div
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb0
import Theorems.hex_8c.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb1
import Theorems.hex_a1.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_samePot_comb
import Theorems.hex_2b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_word_map
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_51.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_sumPot_expand
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_T_algebraic_square_base_intersection
import Theorems.hex_78.hex_68.Thm_GlobalTheory_T_arithmetic_intersection_multilinear_polar
import Theorems.hex_7c.hex_fd.Thm_GlobalTheory_T_intersection_number_pullback_degree_alt
import Theorems.hex_06.hex_78.Thm_GlobalTheory_T_realisation_potential_degree_compatibility
import Theorems.hex_9f.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_full_243498093bd1
import Theorems.hex_02.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_mcPts_not_mem_mcPts_dd9f6b21ff26
import Theorems.hex_61.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_halfInvLine_h_of_pos_2cba2ddf9fad
import Theorems.hex_be.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_halfInvLine_52cbab56b65e
import Theorems.hex_46.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Inter_ZeroSetNull_proof_0cad4f7395e4
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.SqAt
section Main
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {d : ℕ} {σ : Type} [Fintype σ]
  {SY : AnSys (d + 1) σ} {P : Ideal (MRing ι)} {Re : Realis SY P} {a₀ : σ} {ε : σ → ℤ}
theorem pts_eq_polar (hE : ResExistsStatement) (Q : SqSys Re a₀ ε) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ Q.an.SW.t₀) (Am : HermLine Q.alg.ιW) (hAmS : IsSmoothHerm Am)
    (hRat : IsRatSectionOn Q.alg.PW Am Q.alg.g Q.alg.h)
    (hAm : ∀ z ∈ mcPts Q.alg.PW, eval z (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) ≠ 0 →
      logNormRat Am Q.alg.g Q.alg.h z = Q.alg.logNormT (combLine (fun a => Re.line a t) ε) z)
    (c : Fin (d + 2) → Option σ → ℤ) :
    ptsIntegral Q.alg.PW (pot fun j => combLine (fun o => Q.ReW.line o t) (c j))
        (Q.alg.logNormT (combLine (fun a => Re.line a t) ε)) =
      (Re.deg : ℝ) * polar (d + 2)
        (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t)) (fun r o => (c r o : ℝ)) := by
  classical
  have hgh : IsMultiHomog (Q.alg.g * Q.alg.h) (Q.alg.dg + Q.alg.dh) :=
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul Q.alg.g_deg Q.alg.h_deg
  have hprime : Q.alg.PW.IsPrime := Q.alg.arithW.2.1.1
  have hghP : Q.alg.g * Q.alg.h ∉ Q.alg.PW := fun hm =>
    (hprime.mem_or_mem hm).elim Q.alg.g_nmem Q.alg.h_nmem
  rw [GroundTheory.Heights₂.Heights.Inter.ZeroSetNull.proof Q.alg.KW Q.alg.ιW Q.alg.PW (d + 2)
    (Q.alg.g * Q.alg.h) _ _ _ (logNormRat Am Q.alg.g Q.alg.h) Q.alg.arithW hgh hghP
    (fun z hz hne => (hAm z hz hne).symm)]
  obtain ⟨N, hN, hNe⟩ := Q.norm_eq
  let Z : Set Q.ReW.R.X :=
    {x | eval (Q.ReW.R.lift x x) (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) = 0}
  have hZ : IsNull Q.ReW.R.A Z := fun j =>
    GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm.full (d + 2) _ _ _ _ Q.ReW.R.toAnRes
      (Q.alg.g * Q.alg.h) _ Q.alg.arithW hgh hghP j
  have hN' : IsNull Q.ReW.R.A (N ∪ Z) := by
    intro j
    rw [Set.preimage_union, Set.inter_union_distrib_left]
    exact measure_union_null (hN j) (hZ j)
  have hpotT : ∀ o, IsPotential Q.an.SW.A (Q.an.SW.potT o t) := fun o =>
    (GlobalTheory.CompanionTheory.Ar.PB.anSys_open_basics _ _ Q.an.SW).2.2.2.1 o t ht ht'
  let Pt : Option σ → LocPot Q.an.SW.X := fun o => Q.an.SW.potT o t
  let Φ : Fin (d + 2) → LocPot Q.an.SW.X := fun j => sumPot (fun o => (c j o : ℝ)) Pt
  have hΦ : ∀ j, IsPotential Q.an.SW.A (Φ j) := fun j => isPotential_sumPot _ _ _ hpotT
  have hre := GlobalTheory.T.realisation_potential_degree_compatibility hE _ _ (d + 2) _ Q.an.SW _ Q.ReW
  have hSame : ∀ j, SamePot Q.ReW.R.A Set.univ
      (potOf Q.ReW.R (combLine (fun o => Q.ReW.line o t) (c j)))
      ((Φ j).pullback Q.ReW.π Q.ReW.holo.1) := fun j =>
    samePot_comb Q.ReW.R _ _ _ Pt (c j) fun o => hre.1 o t ht ht'
  have hsmooth : ∀ j, IsSmoothHerm (combLine (fun o => Q.ReW.line o t) (c j)) := fun j =>
    GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine (fun o => Q.ReW.line_smooth o t ht ht') _
  have hw : ∀ w : Fin (d + 2) → Option σ,
      MIntegrable Q.an.SW.A (fun i => Pt (w i)) (Q.an.gT t) := fun w =>
    mIntegrable_gT Q.an ht (ht'.trans Q.an.t₀_le) _ fun i => hpotT _
  have hNull : IsNull Q.an.SW.A (Set.univ : Set Q.an.SW.X)ᶜ := fun j => by simp
  have hexp := GlobalTheory.CompanionTheory.Ar.PB.mInt_sumPot_expand (d + 2) Q.an.SW.X Q.an.SW.A (Option σ) Set.univ Pt
    (fun r o => (c r o : ℝ)) (Q.an.gT t) hNull
    (fun o x _ => GlobalTheory.CompanionTheory.Ar.Cmp.isC2At_of_isPotential _ (hpotT o) x) hw
  have hEq : ∀ x ∉ N ∪ Z, logNormRat Am Q.alg.g Q.alg.h (Q.ReW.R.lift x x) = Q.an.gT t (Q.ReW.π x) := by
    intro x hx
    have hxN : x ∉ N := fun h => hx (Or.inl h)
    have hxZ : x ∉ Z := fun h => hx (Or.inr h)
    rw [hAm _ (Q.ReW.R.mem x x (Q.ReW.R.mem_U x)) hxZ, hNe t ht ht' x hxN]
    rfl
  have hbr := GlobalTheory.T.intersection_number_pullback_degree_alt hE _ _ Q.alg.PW Q.ReW.J (d + 2) Q.ReW.R Q.an.SW.X Q.an.SW.A Q.ReW.π Q.ReW.holo
    Q.ReW.deg Q.ReW.br Q.alg.arithW Q.ReW.degree (fun j => combLine (fun o => Q.ReW.line o t) (c j)) Φ
    hsmooth hΦ hSame Am Q.alg.g Q.alg.h (Q.an.gT t) (N ∪ Z) hAmS hRat hN' hEq hexp.1
  rw [hbr, Q.deg_eq]
  congr 1
  exact hexp.2
end Main
end GlobalTheory.CompanionTheory.Ar.PB.SqAt
end
end
section
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.SqAt
theorem first_half_at_scale : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (d : ℕ) (σ : Type) [Fintype σ]
    (SY : AnSys (d + 1) σ) (P : Ideal (MRing ι)) (Re : Realis SY P) (a₀ : σ) (ε : σ → ℤ)
    (Q : SqSys Re a₀ ε) (n : σ → ℤ), n a₀ = 0 → ∀ t, 0 < t → t ≤ Q.an.SW.t₀ →
    polar (d + 2) (Re.num II t) (fun _ a => (n a : ℝ)) = 0 ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ d + 2 →
      polar (d + 2) (Re.num II t) (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ)) =
        -∑ i ∈ Finset.range k, polar (d + 2)
          (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
          (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
  intro hI II hII K _ ι _ d σ _ SY P Re a₀ ε Q n hn t ht ht'
  classical
  have htY : t ≤ SY.t₀ := ht'.trans Q.an.t₀_le
  let LY : σ → HermLine ι := fun a => Re.line a t
  let LW : Option σ → HermLine Q.alg.ιW := fun o => Q.ReW.line o t
  have hsY : ∀ a, IsSmoothHerm (LY a) := fun a => Re.line_smooth a t ht htY
  have hsW : ∀ o, IsSmoothHerm (LW o) := fun o => Q.ReW.line_smooth o t ht ht'
  have hne : ∀ k, Nonempty (ι k) := by
    obtain ⟨z, hz, -⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.exists_mcPts_not_mem_mcPts Re.arith Re.R.nondeg
    intro k
    obtain ⟨i, -⟩ := hz.1 k
    exact ⟨i⟩
  have hdegpos : (Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Re.deg_pos.ne'
  have hpol : ∀ c : Fin (d + 2) → σ → ℤ, polar (d + 2) (Re.num II t) (fun r a => (c r a : ℝ)) =
      II K ι P (d + 2) (fun r => combLine LY (c r)) / Re.deg := by
    intro c
    rw [(GlobalTheory.T.arithmetic_intersection_multilinear_polar hI.metricLocal II hII K ι σ P (d + 2) LY c Re.arith hsY).2]
    exact polar_div _ _ _ _
  let Xi : HermLine ι := combLine LY ε
  let A : HermLine ι := combLine LY n
  let X₀ : HermLine Q.alg.ιW := combLine LW (i0 ε)
  let X₁ : HermLine Q.alg.ιW := combLine LW (i1 a₀ ε)
  let A₀ : HermLine Q.alg.ιW := combLine LW (i0 n)
  have hXia : Xi.a = (combLine Re.ref ε).a := by
    funext k
    show ∑ x, ε x * (Re.line x t).a k = ∑ x, ε x * (Re.ref x).a k
    simp only [Re.line_deg]
  have hsXi : IsSmoothHerm Xi := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hsA : IsSmoothHerm A := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hs0 : IsSmoothHerm X₀ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hs1 : IsSmoothHerm X₁ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hp0 : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) Xi X₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW ε fun a => Q.pull0 a t
  have hp1 : IsPullHerm (Q.alg.κ 1) (Q.alg.v 1) Xi X₁ :=
    pull_comb1 Q.alg hne LY LW a₀ ε (fun a => Q.pull0 a t) (Q.pull1 t) fun a h => Q.base a h t
  have hpA : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) A A₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW n fun a => Q.pull0 a t
  have hbase : FromBase Q.k₀ A := fromBase_comb LY a₀ n hn fun a h => Q.base a h t
  have hF := GlobalTheory.T.algebraic_square_base_intersection hI II hII K ι P d Q.k₀ _ Q.alg Xi X₀ X₁ hXia hsXi hp0 hp1 A A₀ hsA hbase hpA
  refine ⟨?_, fun k hk hk2 => ?_⟩
  · have h := hpol fun _ => n
    rw [h, hF.1, zero_div]

  have hc : ∀ k', 2 * ((Q.alg.dg k' : ℤ) - Q.alg.dh k') = -(X₀.a k' + X₁.a k') := by
    intro k'
    rw [Q.alg.deg_eq k', hp0.1, hp1.1, hXia]
  let Am : HermLine Q.alg.ιW :=
    GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine X₀ X₁ (fun k' => (Q.alg.dg k' : ℤ) - Q.alg.dh k') hc
  have hAmS : IsSmoothHerm Am := GroundTheory.Heights₂.Heights.Inter.DiagRAux.isSmoothHerm_halfInvLine hs0 hs1 _ hc
  have hRat : IsRatSectionOn Q.alg.PW Am Q.alg.g Q.alg.h :=
    ⟨Q.alg.dg, Q.alg.dh, Q.alg.g_deg, Q.alg.h_deg, Q.alg.g_nmem, Q.alg.h_nmem, fun _ => rfl⟩
  have hAm : ∀ z ∈ mcPts Q.alg.PW, eval z (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) ≠ 0 →
      logNormRat Am Q.alg.g Q.alg.h z = Q.alg.logNormT Xi z := by
    intro z hz hne'
    rw [map_mul, eval_mul] at hne'
    have hgz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.g)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (left_ne_zero_of_mul hne')
    have hhz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.h)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (right_ne_zero_of_mul hne')
    have h0 := X₀.pos z hz.1
    have h1 := X₁.pos z hz.1
    have hAmz : Am.h z = (X₀.h z * X₁.h z) ^ (-(1 / 2 : ℝ)) :=
      GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine_h_of_pos _ _ _ _ z hz.1
    unfold logNormRat AlgSq.logNormT
    rw [hAmz, Real.log_div (div_ne_zero hgz hhz) (Real.rpow_pos_of_pos (mul_pos h0 h1) _).ne',
      Real.log_rpow (mul_pos h0 h1), Real.log_mul h0.ne' h1.ne', hp0.2 z, hp1.2 z]
    ring
  have hkey := fun c => SqAt.pts_eq_polar hI.resExists Q ht ht' Am hAmS hRat hAm c

  let cst : (Option σ → ℤ) → Option σ → ℝ := fun f o => (f o : ℝ)
  have hc0 : ∀ c : σ → ℤ, cst (i0 c) = Q.an.pull0 fun a => (c a : ℝ) := by
    intro c
    funext o
    cases o <;> simp [cst, i0, AnSq.pull0]
  have hc1 : cst (i1 a₀ ε) = Q.an.pull1 fun a => (ε a : ℝ) := by
    funext o
    cases o with
    | none => simp [cst, i1, AnSq.pull1]
    | some a =>
      by_cases h : a = a₀ <;> simp [cst, i1, AnSq.pull1, h]
  let Wd : ℕ → Fin (d + 1) → Option σ → ℤ := fun i => word (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
  have hcons : ∀ (x : Option σ → ℤ) (i : ℕ),
      (Fin.cons (combLine LW x) (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW) =
        fun j => combLine LW ((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) j) := by
    intro x i
    have e : word (d + 1) k i X₀ X₁ A₀ = fun j => combLine LW (Wd i j) :=
      word_map (combLine LW) (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
    rw [e]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have hcast : ∀ (x : Option σ → ℤ) (i : ℕ),
      (fun r o => (((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) r o : ℤ) : ℝ)) =
        Fin.cons (α := fun _ => Option σ → ℝ) (cst x)
          (word (d + 1) k i (Q.an.pull0 fun a => (ε a : ℝ)) (Q.an.pull1 fun a => (ε a : ℝ))
            (Q.an.pull0 fun a => (n a : ℝ))) := by
    intro x i
    rw [← hc0 ε, ← hc1, ← hc0 n, word_map cst]
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · rfl
    · rfl
  have hs : ∀ i, ptsIntegral Q.alg.PW (pot (Fin.cons X₀ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) -
      ptsIntegral Q.alg.PW (pot (Fin.cons X₁ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) =
      (Re.deg : ℝ) * polar (d + 2) (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
        (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
    intro i
    rw [hcons (i0 ε) i, hcons (i1 a₀ ε) i, hkey, hkey, hcast, hcast, ← mul_sub, hc0 ε, hc1]
    unfold AnSq.wcoef
    rw [polar_cons_sub]
  have hmix : (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ) : Fin (d + 2) → σ → ℝ) =
      fun r a => ((mix (2 * k) ε n r : σ → ℤ) a : ℝ) := by
    funext r a
    simp only [mix]
    split_ifs <;> rfl
  have hmixL : (fun r => combLine LY ((mix (2 * k) ε n : Fin (d + 2) → σ → ℤ) r)) = mix (2 * k) Xi A := by
    funext r
    simp only [mix]
    split_ifs <;> rfl
  rw [hmix, hpol, hmixL, hF.2 k hk hk2, Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum]
  field_simp
end GlobalTheory.CompanionTheory.Ar.PB
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
theorem solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (d : ℕ) (σ : Type) [Fintype σ] (SY : AnSys (d + 1) σ) (P : Ideal (MRing ι)) (Re : Realis SY P) (a₀ : σ) (ε : σ → ℤ) (Q : SqSys Re a₀ ε) (n : σ → ℤ), n a₀ = 0 → ∀ t, 0 < t → t ≤ Q.an.SW.t₀ → polar (d + 2) (Re.num II t) (fun _ a => (n a : ℝ)) = 0 ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ d + 2 → polar (d + 2) (Re.num II t) (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ)) = -∑ i ∈ Finset.range k, polar (d + 2) (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t)) (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.first_half_at_scale | exact GlobalTheory.CompanionTheory.Ar.PB.first_half_at_scale | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.first_half_at_scale <;> assumption)
