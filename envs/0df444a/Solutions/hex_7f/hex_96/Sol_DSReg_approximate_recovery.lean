-- Prove2me | solution 1 for DSReg.approximate_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:20:32.552082+00:00
-- url     : https://prove2.me/submissions/f705fb62-bcec-42b0-90ec-884dd0c7c902

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → Fin p → ℝ) (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z)
    (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (h : (Fin d → ℝ) → Fin d → ℝ) (hhm : Measurable h) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh : ∀ᵐ z ∂μ, h z = Q.mulVec z)
    (hsd : StructuralDiversity (footprint μ (depJac g)))
    (hfnc : FunctionalNoCancellation μ (depJac g)) (hd : 2 ≤ d)
    (M : ℝ) (hM : ∀ᵐ z ∂μ, ∀ r, vecNorm (fun i => depJac g z r i) ≤ M)
    (E : (Fin d → ℝ) → Matrix (Fin p) (Fin d) ℝ) (hEm : ∀ r i, Measurable fun z => E z r i)
    (ε : ℝ) (hE : ∀ᵐ z ∂μ, ∀ r, vecNorm (fun i => E z r i) ≤ ε)
    (τ : ℝ) (hτ : ε < τ) (δ : ℝ) (hδ : 0 < δ)
    (hcond : ((τ + ε : ℝ) : EReal) < (sigmaMin μ (depJac g) : EReal) * rhoStar μ (depJac g) δ) :
    (∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ R' ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      threshCount μ (fun z => depJac g z + E z) Q τ R ≤
        threshCount μ (fun z => depJac g z + E z) Q τ R') ∧
    ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (∀ R' ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        threshCount μ (fun z => depJac g z + E z) Q τ R ≤
          threshCount μ (fun z => depJac g z + E z) Q τ R') →
      distSP (R * Q) < δ := by
  classical
  let D := depJac g
  have activity (r : Fin p) (hr : (activeRow μ (depJac g) r).Nonempty)
      (c : Fin d → ℝ) (hc : ∀ i, i ∉ activeRow μ (depJac g) r → c i = 0) (hc1 : vecNorm c ≤ 1)
      (t : ℝ) (ht0 : 0 ≤ t) (ht : t < sigmaRow μ (depJac g) r * vecNorm c) :
      0 < (μ {z | t < |∑ i, c i * depJac g z r i|}).toReal := by
    have aux : (sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 - t ^ 2) / M ^ 2 ≤
        (μ {z | t < |∑ i, c i * depJac g z r i|}).toReal ∧
      0 < (sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 - t ^ 2) / M ^ 2 := by
      classical
      let D := depJac g
      let f := fun z => ∑ i, c i * D z r i
      have norm_sq (v : Fin d → ℝ) : vecNorm v ^ 2 = ∑ i, v i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have point : ∀ᵐ z ∂μ, |f z| ≤ M := by
        filter_upwards [hM] with z hz
        have hb := hz r
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => D z r i)
        rw [← norm_sq, ← norm_sq] at hcs
        have hcn : 0 ≤ vecNorm c := Real.sqrt_nonneg _
        have hdn : 0 ≤ vecNorm (fun i => D z r i) := Real.sqrt_nonneg _
        have hm : vecNorm c * vecNorm (fun i => D z r i) ≤ M :=
          (mul_le_of_le_one_left hdn hc1).trans hb
        apply le_of_sq_le_sq _ (hdn.trans hb)
        rw [sq_abs]
        exact hcs.trans (by nlinarith [sq_le_sq' (by nlinarith [mul_nonneg hcn hdn]) hm])
      have mf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.mul (hmeas r i)
      let T := {z | t < |f z|}
      have mt : MeasurableSet T := measurableSet_lt measurable_const mf.abs
      have major : ∀ᵐ z ∂μ, f z ^ 2 ≤ t ^ 2 + T.indicator (fun _ => M ^ 2) z := by
        filter_upwards [point] with z hz
        by_cases h : z ∈ T
        · rw [Set.indicator_of_mem h]
          nlinarith [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2, sq_nonneg t]
        · rw [Set.indicator_of_notMem h, add_zero]
          have ht' : |f z| ≤ t := le_of_not_gt h
          nlinarith [sq_le_sq' (abs_le.mp ht').1 (abs_le.mp ht').2]
      have ig : Integrable (fun z => t ^ 2 + T.indicator (fun _ => M ^ 2) z) μ :=
        (integrable_const _).add ((integrable_const _).indicator mt)
      have iff' : Integrable (fun z => f z ^ 2) μ := ig.mono' (mf.pow_const 2).aestronglyMeasurable
        (by filter_upwards [major] with z hz; simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hz)
      have upper := integral_mono_ae iff' ig major
      rw [integral_add (integrable_const _) ((integrable_const _).indicator mt), integral_const,
        integral_indicator mt, setIntegral_const] at upper
      let q := fun (v : Fin d → ℝ) => ∑ i, ∑ j, v i * rowGram μ D r i j * v j
      have bound_entry (z) (i : Fin d) : |D z r i| ≤ vecNorm (fun k => D z r k) :=
        Real.abs_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (D z r k)) (Finset.mem_univ i))
      have prodInt (i j) : Integrable (fun z => D z r i * D z r j) μ := by
        apply Integrable.mono' (g := fun _ => M * M) (integrable_const _) ((hmeas r i).mul (hmeas r j)).aestronglyMeasurable
        filter_upwards [hM] with z hz
        change |D z r i * D z r j| ≤ M * M
        rw [abs_mul]
        exact mul_le_mul ((bound_entry z i).trans (hz r)) ((bound_entry z j).trans (hz r)) (abs_nonneg _) ((abs_nonneg _).trans ((bound_entry z i).trans (hz r)))
      have gram (v : Fin d → ℝ) : q v = ∫ z, (∑ i, v i * D z r i)^2 ∂μ := by
        let F := fun i j z => v i * (D z r i * D z r j) * v j
        have it (i j) : Integrable (F i j) μ := ((prodInt i j).const_mul _).mul_const _
        have expand (z) : (∑ i, v i * D z r i)^2 = ∑ i, ∑ j, F i j z := by
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp [F]
          ring
        simp_rw [expand]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => it i j)]
        unfold q
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => it i j)]
        simp [F,rowGram,integral_mul_const,integral_const_mul]
      have lower : sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
        let v := fun i => c i / vecNorm c
        have hn : 0 < vecNorm c := by
          have := Real.sqrt_nonneg (∑ i, c i ^ 2)
          by_contra! h
          have e : vecNorm c = 0 := le_antisymm h this
          simp [e] at ht
          linarith
        have unit : vecNorm v = 1 := by
          change Real.sqrt (∑ i, (c i / vecNorm c) ^ 2) = 1
          simp only [div_pow, ← Finset.sum_div]
          rw [← norm_sq c, div_self (pow_ne_zero _ hn.ne'), Real.sqrt_one]
        let u : {u : Fin d → ℝ // (∀ i, i ∉ activeRow μ (depJac g) r → u i = 0) ∧ vecNorm u = 1} :=
          ⟨v, fun i hi => by simp [v,hc i hi], unit⟩
        let I := {u : Fin d → ℝ // (∀ i, i ∉ activeRow μ (depJac g) r → u i = 0) ∧ vecNorm u = 1}
        letI : Nonempty I := ⟨u⟩
        have qpos (w : I) : 0 ≤ q w.val := (gram _).symm ▸ integral_nonneg fun _ => sq_nonneg _
        have bdd : BddBelow (Set.range (fun w : I => q w.val)) := ⟨0,fun x ⟨w,h⟩ => h ▸ qpos w⟩
        have lowerUnit : sigmaRow μ (depJac g) r ^ 2 ≤ q u.val := by
          change (Real.sqrt (⨅ w : I, q w.val)) ^ 2 ≤ _
          rw [Real.sq_sqrt (le_ciInf qpos)]
          exact ciInf_le bdd u
        have scale : q u.val * vecNorm c ^ 2 = q c := by
          dsimp [q,u,v]
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          field_simp [hn.ne']
        rw [← gram c, ← scale]
        exact mul_le_mul_of_nonneg_right lowerUnit (sq_nonneg _)
      have pos : 0 < sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 - t ^ 2 := by
        nlinarith [mul_self_lt_mul_self ht0 ht]
      simp [Measure.real, smul_eq_mul] at upper
      have hm2 : 0 < M ^ 2 := by
        by_contra! hh
        have he := le_antisymm hh (sq_nonneg M)
        rw [he, mul_zero, add_zero] at upper
        linarith
      exact ⟨(div_le_iff₀ hm2).mpr (by linarith), div_pos pos hm2⟩
    exact aux.2.trans_le aux.1
  let N := threshCount μ (fun z => depJac g z + E z) Q τ
  let Attained := fun n => ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, N R = n
  have ex : ∃ n, Attained n := ⟨N 1, 1, Submonoid.one_mem _, rfl⟩
  obtain ⟨A, hA, val⟩ := Nat.find_spec ex
  constructor
  · exact ⟨A,hA,fun R hR => val.trans_le (Nat.find_min' ex ⟨R,hR,rfl⟩)⟩
  intro R hR least
  by_contra! far
  let U := (R * Q).transpose
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr (Submonoid.mul_mem _ hR hQ)
  have rinv := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have compare := least Q.transpose (Matrix.transpose_mem_unitaryGroup_iff.mpr hQ)
  have base (z) : (depJac g z + E z) * Q.transpose * Q.transpose.transpose = depJac g z + E z := by simp [Matrix.mul_assoc,rinv]
  have perturb : ∀ᵐ z ∂μ, ∀ r j, |(E z * U) r j| ≤ ε := by
    filter_upwards [hE] with z hz r j
    have unit : ∑ i, U i j ^ 2 = 1 := by
      simpa [Matrix.mul_apply,sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) j) j
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => E z r i) (fun i => U i j)
    rw [unit,mul_one] at cs
    exact (by simpa [vecNorm,Matrix.mul_apply] using Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using cs) : |(E z * U) r j| ≤ vecNorm (fun i => E z r i)).trans (hz r)
  let k := sStar μ D
  have count0 : supportCount μ D = k := by
    unfold supportCount k sStar footprint aeSupport
    simp only [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,Finset.card_filter,Fintype.sum_prod_type_right]
  have basele : N Q.transpose ≤ k := by
    rw [← count0]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨r,j⟩ hp
    change 0 < μ {z | τ < |((depJac g z + E z) * Q.transpose * Q.transpose.transpose) r j|} at hp
    simp only [base,Matrix.add_apply] at hp
    by_contra hn
    change ¬ IsActive μ (fun z => D z r j) at hn
    simp only [IsActive,not_lt,nonpos_iff_eq_zero,← ae_iff] at hn
    apply hp.ne'
    suffices hz : ∀ᵐ z ∂μ, ¬ τ < |D z r j + E z r j| by simpa using (ae_iff.mp hz)
    filter_upwards [hn,hE] with z hz hze
    have he := (Real.abs_le_sqrt (Finset.single_le_sum (s := Finset.univ) (fun i _ => sq_nonneg (E z r i)) (Finset.mem_univ j))).trans (hze r)
    change ¬ τ < |D z r j + E z r j|
    simpa [hz] using not_lt.mpr (he.trans hτ.le)
  have spT (P : Matrix (Fin d) (Fin d) ℝ) (sp : IsSignedPerm P) : IsSignedPerm P.transpose := by
    obtain ⟨s,a,ha,e⟩ := sp
    refine ⟨s.symm,fun i => a (s.symm i),fun i => ha _,fun i j => ?_⟩
    change P j i = _
    rw [e]
    by_cases h : j = s.symm i
    · subst j; simp
    · have ne : i ≠ s j := fun h' => h (by simp [h'])
      simp [h,ne]
  have oneSP : IsSignedPerm (1 : Matrix (Fin d) (Fin d) ℝ) :=
    ⟨Equiv.refl _,fun _=>1,by simp,by intro i j; simp [Matrix.one_apply,eq_comm]⟩
  letI : Nonempty {P : Matrix (Fin d) (Fin d) ℝ // IsSignedPerm P} := ⟨⟨1,oneSP⟩⟩
  have farU : δ ≤ distSP U := by
    apply le_ciInf
    intro P
    have le := ciInf_le (f := fun P : {P : Matrix (Fin d) (Fin d) ℝ // IsSignedPerm P} => frobNorm (R*Q-P.val))
      (show BddBelow _ from ⟨0,fun x ⟨P,h⟩ => h ▸ Real.sqrt_nonneg _⟩) ⟨P.val.transpose,spT _ P.property⟩
    exact (far.trans le).trans_eq (by unfold frobNorm; congr 1; rw [Finset.sum_comm]; rfl)
  let σ := sigmaMin μ D
  let ρ := rhoStarU μ D U
  have sn : 0 ≤ σ := Real.iInf_nonneg fun _ => Real.sqrt_nonneg _
  have small : τ + ε < σ * ρ := by
    have hle : rhoStar μ D δ ≤ (ρ:EReal) := (iInf_le _ U).trans (iInf_le _ ⟨hU,farU⟩)
    exact_mod_cast hcond.trans_le (mul_le_mul_of_nonneg_left hle (show (0:EReal) ≤ (σ:EReal) by exact_mod_cast sn))
  have pn : Nonempty (Fin p) := by
    by_contra! hn
    have e : footprint μ D (⟨0,by omega⟩ : Fin d) = footprint μ D ⟨1,by omega⟩ := by ext r; exact isEmptyElim r
    exact hsd _ _ (by intro h; have := congrArg Fin.val h; simp at this) e
  obtain ⟨r0⟩ := pn
  have en : 0 ≤ ε := by obtain ⟨z,hz⟩ := hE.exists; exact (Real.sqrt_nonneg _).trans (hz r0)
  have tn : 0 ≤ τ + ε := by linarith
  have rp : 0 < ρ := by by_contra! hn; exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos sn hn)) (tn.trans_lt small)
  let mass := fun x : Fin p × Fin d => colMass μ D U x.1 x.2
  let F := Finset.univ.filter (fun x => ρ ≤ mass x)
  let L := (Finset.univ.val.map mass).sort (· ≥ ·)
  have big : k < F.card := by
    have ord (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (n : ℕ) (h : ρ ≤ l.getD n 0) :
        n < l.countP (fun v => decide (ρ ≤ v)) := by
      induction l generalizing n with
      | nil => simp at h; linarith
      | cons a l ih =>
        obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
        cases n with
        | zero => change ρ ≤ a at h; simp [List.countP_cons,h]
        | succ n =>
          change ρ ≤ l.getD n 0 at h
          have nn : n < l.length := by by_contra! hn; rw [List.getD_eq_default l 0 hn] at h; exact rp.not_ge h
          have mem : l.getD n 0 ∈ l := by rw [List.getD_eq_getElem l 0 nn]; exact List.getElem_mem ..
          have ga := h.trans (ha _ mem)
          simpa [List.countP_cons,ga] using ih hl n h
    have hh := ord L (Multiset.pairwise_sort ..) k (show ρ ≤ L.getD k 0 from le_rfl)
    rw [← Multiset.coe_countP (p := fun v => ρ ≤ v), show (↑L : Multiset ℝ) = _ from Multiset.sort_eq .., Multiset.countP_map] at hh
    exact hh
  have many : F.card ≤ N R := by
    change F.card ≤ Set.ncard _
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]
    apply Finset.card_le_card
    rintro ⟨r,j⟩ hx
    have hm := (Finset.mem_filter.mp hx).2
    change ρ ≤ colMass μ D U r j at hm
    let I := activeRow μ D r
    let c := I.indicator (fun i => U i j)
    have ce : vecNorm c = colMass μ D U r j := by
      unfold vecNorm colMass
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change (I.indicator (fun i => U i j) i)^2 = I.indicator (fun i => U i j ^ 2) i
      by_cases hi : i ∈ I <;> simp [Set.indicator,hi]
    have hr : I.Nonempty := by
      by_contra! hi
      have e : I = ∅ := hi
      have : vecNorm c = 0 := by simp [c,e,vecNorm]
      linarith
    have unit : ∑ i, U i j ^ 2 = 1 := by simpa [Matrix.mul_apply,sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) j) j
    have cn : vecNorm c ≤ 1 := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by norm_num,?_⟩
      rw [one_pow,← unit]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ I <;> simp [c,Set.indicator,hi,sq_nonneg]
    have sig : σ ≤ sigmaRow μ D r := ciInf_le (f := fun i : {i : Fin p // (activeRow μ D i).Nonempty} => sigmaRow μ D i.val) ⟨0,fun x ⟨i,h⟩ => h ▸ Real.sqrt_nonneg _⟩ ⟨r,hr⟩
    have prob := activity r hr c (by intro i hi; simp [c,Set.indicator,show i ∉ I from hi]) cn (τ+ε) tn
      (small.trans_le (by rw [ce]; exact mul_le_mul sig hm rp.le (Real.sqrt_nonneg _)))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! inactive
    have z0 : ∀ᵐ z ∂μ, ¬ τ < |((D z + E z) * U) r j| := by
      rw [ae_iff]
      simpa [U, Matrix.transpose_mul, ← Matrix.mul_assoc] using (nonpos_iff_eq_zero.mp inactive)
    have outside : ∀ᵐ z ∂μ, ∀ i, i ∉ I → D z r i = 0 := by
      apply ae_all_iff.mpr
      intro i
      by_cases hi : i ∈ I
      · simp [hi]
      · have nz : ¬ IsActive μ (fun z => D z r i) := hi
        simp only [IsActive, not_lt,nonpos_iff_eq_zero,← ae_iff] at nz
        filter_upwards [nz] with z hz using fun _ => hz
    have null : μ {z | τ+ε < |∑ i, c i * D z r i|} = 0 := by
      suffices hz : ∀ᵐ z ∂μ, ¬ τ+ε < |∑ i, c i * D z r i| by simpa using ae_iff.mp hz
      filter_upwards [outside,z0,perturb] with z hz hbad herr
      have eq : ∑ i, c i * D z r i = (D z * U) r j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ I
        · simp [c,Set.indicator,hi,mul_comm]
        · simp [c,Set.indicator,hi,hz i hi]
      change ¬ τ + ε < _
      rw [eq]
      apply not_lt.mpr
      have he := herr r j
      rw [Matrix.add_mul,Matrix.add_apply,not_lt] at hbad
      exact (by simpa using abs_sub ((D z * U) r j + (E z * U) r j) ((E z * U) r j) : |(D z * U) r j| ≤ |(D z * U) r j + (E z * U) r j| + |(E z * U) r j|).trans (add_le_add hbad he)
    exact (ENNReal.toReal_pos_iff.mp prob).1.ne' null
  exact (not_lt_of_ge ((compare.trans basele) : N R ≤ k)) (big.trans_le many)

end DSReg
