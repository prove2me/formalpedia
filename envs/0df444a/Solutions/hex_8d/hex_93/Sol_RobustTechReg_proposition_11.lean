-- Prove2me | solution 1 for RobustTechReg.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:21:34.568286+00:00
-- url     : https://prove2.me/submissions/0e044f60-550c-42c6-84c4-4f1e6c3c8781

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_12.hex_93.Def_RobustTechReg_staticTax

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

open Set Function

variable {v : StatePayoff} {L : TechSpace}

private lemma inRange (L : TechSpace) {x : ℝ} (hx : x ∈ L.carrier) :
    x ∈ Icc (0 : ℝ) L.top := ⟨L.nonneg hx, le_csSup L.isCompact.bddAbove hx⟩

private lemma topMem (L : TechSpace) : L.top ∈ L.carrier :=
  L.isCompact.sSup_mem L.nonempty

private lemma indCont (hv : IsPrincipalPayoff v) (L : TechSpace) (p : ℝ) :
    ContinuousOn (v.ind p) L.carrier := by
  have hg := hv.good_C1.continuousOn.mono L.nonneg
  have hb := hv.bad_C1.continuousOn.mono L.nonneg
  exact (continuousOn_const.mul hg).add (continuousOn_const.mul hb)

private lemma best (hv : IsPrincipalPayoff v) (L : TechSpace) (p : ℝ) :
    IsGreatest {x | x ∈ L.carrier ∧ ∀ y ∈ L.carrier, v.ind p y ≤ v.ind p x}
      (staticOpt v L p) := by
  let A := {x | x ∈ L.carrier ∧ ∀ y ∈ L.carrier, v.ind p y ≤ v.ind p x}
  obtain ⟨z, hz, hmax⟩ := L.isCompact.exists_isMaxOn L.nonempty (indCont hv L p)
  have hn : A.Nonempty := ⟨z, hz, fun _ h => hmax h⟩
  have hc : IsCompact A := by
    have he : A = {x ∈ L.carrier | v.ind p z ≤ v.ind p x} := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2 z hz⟩, fun h => ⟨h.1, fun _ ht => (hmax ht).trans h.2⟩⟩
    rw [he]
    exact L.isCompact.of_isClosed_subset
      (L.isCompact.isClosed.isClosed_le continuousOn_const (indCont hv L p)) fun _ h => h.1
  exact ⟨hc.sSup_mem hn, fun _ h => le_csSup hc.bddAbove h⟩

private lemma optMono (hv : IsPrincipalPayoff v) (L : TechSpace) : Monotone (staticOpt v L) := by
  intro p q hpq
  rcases hpq.eq_or_lt with rfl | h
  · exact le_rfl
  by_contra! hlt
  obtain ⟨⟨hx, hpx⟩, _⟩ := best hv L p
  obtain ⟨⟨hy, hqy⟩, _⟩ := best hv L q
  have hg := hv.good_strictMono (L.nonneg hy) (L.nonneg hx) hlt
  have hb := hv.bad_strictAnti (L.nonneg hy) (L.nonneg hx) hlt
  have a := hpx _ hy
  have b := hqy _ hx
  unfold StatePayoff.ind at a b
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hg), mul_pos (sub_pos.mpr h) (sub_pos.mpr hb)]

private lemma reachedCompact (hv : IsPrincipalPayoff v) (L : TechSpace) (t : ℝ) :
    IsCompact {p | p ∈ Icc (0 : ℝ) 1 ∧ t ≤ staticOpt v L p} := by
  let K := Icc (0 : ℝ) 1 ×ˢ (L.carrier ∩ Ici t)
  have hc : IsCompact K := isCompact_Icc.prod (L.isCompact.inter_right isClosed_Ici)
  let G := K ∩ ⋂ y ∈ L.carrier, {z : ℝ × ℝ | z ∈ K ∧ v.ind z.1 y ≤ v.ind z.1 z.2}
  have hG : IsCompact G := by
    refine hc.inter_right (isClosed_biInter fun y _ => hc.isClosed.isClosed_le ?_ ?_)
    · unfold StatePayoff.ind
      fun_prop
    · have hm : MapsTo Prod.snd K (Ici (0 : ℝ)) := fun _ h => L.nonneg h.2.1
      have hg := hv.good_C1.continuousOn.comp continuous_snd.continuousOn hm
      have hb := hv.bad_C1.continuousOn.comp continuous_snd.continuousOn hm
      exact (continuous_fst.continuousOn.mul hg).add
        ((continuousOn_const.sub continuous_fst.continuousOn).mul hb)
  have he : Prod.fst '' G = {p | p ∈ Icc (0 : ℝ) 1 ∧ t ≤ staticOpt v L p} := by
    ext p
    constructor
    · rintro ⟨⟨p, x⟩, ⟨hk, hg⟩, rfl⟩
      refine ⟨hk.1, le_trans (show t ≤ x from hk.2.2) ((best hv L p).2 ?_)⟩
      exact ⟨hk.2.1, fun y hy => (mem_iInter₂.mp hg y hy).2⟩
    · rintro ⟨hp, ht⟩
      have hk : (p, staticOpt v L p) ∈ K := ⟨hp, (best hv L p).1.1, ht⟩
      exact ⟨_, ⟨hk, mem_iInter₂.mpr fun y hy => ⟨hk, (best hv L p).1.2 _ hy⟩⟩, rfl⟩
  rw [← he]
  exact hG.image continuous_fst

private lemma firstReach (hv : IsPrincipalPayoff v) (L : TechSpace) {t : ℝ} (ht : t ≤ L.top) :
    IsLeast {p | p ∈ Icc (0 : ℝ) 1 ∧ t ≤ staticOpt v L p} (staticBeliefInverse v L t) := by
  rw [staticBeliefInverse]
  split
  · rename_i h
    exact ⟨⟨⟨le_rfl, zero_le_one⟩, h.le.trans (inRange L (best hv L 0).1.1).1⟩,
      fun _ h => h.1.1⟩
  rw [if_neg ht.not_gt]
  have htop : L.top ≤ staticOpt v L 1 := by
    refine (best hv L 1).2 ⟨topMem L, fun z hz => ?_⟩
    simpa [StatePayoff.ind] using hv.good_strictMono.monotoneOn (L.nonneg hz)
      (L.nonneg (topMem L)) (inRange L hz).2
  have hc := reachedCompact hv L t
  exact ⟨hc.sInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, ht.trans htop⟩,
    fun _ h => csInf_le hc.bddBelow h⟩

private lemma invRange (hv : IsPrincipalPayoff v) (L : TechSpace) (t : ℝ) :
    staticBeliefInverse v L t ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt t L.top with h|h
  · exact (firstReach hv L h).1.1
  · rw [staticBeliefInverse, if_neg ((inRange L (topMem L)).1.trans h.le).not_gt, if_pos h]
    exact ⟨zero_le_one, le_rfl⟩

private lemma invMono (hv : IsPrincipalPayoff v) (L : TechSpace) :
    Monotone (staticBeliefInverse v L) := by
  intro a b hab
  rcases le_or_gt b L.top with h|h
  · have k := (firstReach hv L h).1
    exact (firstReach hv L (hab.trans h)).2 ⟨k.1, hab.trans k.2⟩
  · have he : staticBeliefInverse v L b = 1 := by
      rw [staticBeliefInverse, if_neg ((inRange L (topMem L)).1.trans h.le).not_gt, if_pos h]
    rw [he]
    exact (invRange hv L a).2

private lemma invStrict (hv : IsPrincipalPayoff v) (L : TechSpace) {p t : ℝ}
    (ht : t ≤ L.top) (h : staticOpt v L p < t) : p < staticBeliefInverse v L t := by
  by_contra! he
  exact h.not_ge ((firstReach hv L ht).1.2.trans (optMono hv L he))

private lemma invLeft (hv : IsPrincipalPayoff v) (L : TechSpace) {x : ℝ} (hx : x ≤ L.top) :
    leftLim (⇑(invMono hv L).stieltjesFunction) x = staticBeliefInverse v L x := by
  let ψ := staticBeliefInverse v L
  let f := (invMono hv L).stieltjesFunction
  have hmono := invMono hv L
  apply le_antisymm
  · apply le_of_tendsto (f.mono.tendsto_leftLim x)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hmono.rightLim_le (show y < x from hy)
  · have h0 : 0 ≤ leftLim (⇑f) x := by
      have hlt : x - 1 < x := by linarith
      exact (invRange hv L _).1.trans ((hmono.le_rightLim le_rfl).trans (f.mono.le_leftLim hlt))
    by_contra! h
    obtain ⟨p, hp, hp'⟩ := exists_between h
    have hpx : staticOpt v L p < x := by
      by_contra! he
      exact hp'.not_ge ((firstReach hv L hx).2 ⟨⟨h0.trans hp.le, hp'.le.trans (invRange hv L x).2⟩, he⟩)
    obtain ⟨t, ht, ht'⟩ := exists_between hpx
    have htf : ψ t ≤ f t := hmono.le_rightLim le_rfl
    exact hp.not_ge ((invStrict hv L (ht'.le.trans hx) ht).le.trans (htf.trans (f.mono.le_leftLim ht')))

private lemma invRight (hv : IsPrincipalPayoff v) (L : TechSpace) {p : ℝ} (hp : p ≤ 1) :
    p ≤ (invMono hv L).stieltjesFunction (staticOpt v L p) := by
  apply ge_of_tendsto ((invMono hv L).tendsto_rightLim _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases le_or_gt t L.top with h|h
  · exact (invStrict hv L h ht).le
  · have he : staticBeliefInverse v L t = 1 := by
      rw [staticBeliefInverse, if_neg ((inRange L (topMem L)).1.trans h.le).not_gt, if_pos h]
    exact hp.trans he.ge

private def spread (u : StatePayoff) (x : ℝ) := u.good x - u.bad x

private lemma spreadProps (hv : IsPrincipalPayoff v) {u : StatePayoff} (hu : u ∈ AgentPrefs v) :
    ContinuousOn (spread u) (Ici (0 : ℝ)) ∧ StrictMonoOn (spread u) (Ici (0 : ℝ)) ∧
    spread u 0 = 0 := by
  obtain ⟨g, hg, hc, rfl⟩ := hu
  have cg : Continuous g := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  refine ⟨(cg.comp_continuousOn hv.good_C1.continuousOn).sub
    (cg.comp_continuousOn hv.bad_C1.continuousOn), ?_, ?_⟩
  · intro x hx y hy hxy
    exact sub_lt_sub (hg (hv.good_strictMono hx hy hxy)) (hg (hv.bad_strictAnti hx hy hxy))
  · simp [spread, StatePayoff.comp, hv.good_zero, hv.bad_zero]

private def credit (f : StieltjesFunction ℝ) (d : ℝ → ℝ) (x : ℝ) :=
  ∫ s in Ico (0 : ℝ) x, d s ∂f.measure

private lemma creditInt (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : IntegrableOn d (Ico x y) f.measure := by
  have hi : IntegrableOn d (Icc x y) f.measure :=
    (hc.mono fun _ h => hx.trans h.1).integrableOn_compact isCompact_Icc
  exact hi.mono_set Ico_subset_Icc_self

private lemma creditMono (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    (hm : StrictMonoOn d (Ici 0)) (hz : d 0 = 0) : Monotone (credit f d) := by
  intro x y h
  refine setIntegral_mono_set (creditInt f hc le_rfl y) ?_
    (Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans_le h⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact hz.ge.trans (hm.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1) hs.1)

private lemma openIntegral (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (∫ s in Ico x y, d s ∂f.measure) = (∫ s in Ioo x y, d s ∂f.measure) +
      (f x - leftLim (⇑f) x) * d x := by
  have hi := creditInt f hc hx y
  have hs : ({x} : Set ℝ) ⊆ Ico x y := singleton_subset_iff.mpr ⟨le_rfl, hxy⟩
  rw [← Ioo_union_left hxy, setIntegral_union (disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton x) (hi.mono_set Ioo_subset_Ico_self) (hi.mono_set hs),
    integral_singleton, measureReal_def, f.measure_singleton,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f.mono.leftLim_le le_rfl)), smul_eq_mul]

private lemma creditDiff (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    credit f d y = credit f d x + (∫ s in Ico x y, d s ∂f.measure) := by
  unfold credit
  rw [← Ico_union_Ico_eq_Ico hx hxy, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
    (creditInt f hc le_rfl x) (creditInt f hc hx y)]

private lemma creditLower (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    (hm : StrictMonoOn d (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (leftLim (⇑f) y - leftLim (⇑f) x) * d x ≤ credit f d y - credit f d x := by
  rw [creditDiff f hc hx hxy, add_sub_cancel_left]
  have hi : IntegrableOn (fun _ : ℝ => d x) (Ico x y) f.measure :=
    integrableOn_const (by rw [f.measure_Ico]; exact ENNReal.ofReal_ne_top)
  have h := setIntegral_mono_on hi (creditInt f hc hx y) measurableSet_Ico
    (fun s hs => hm.monotoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hs.1)) hs.1)
  rw [setIntegral_const, measureReal_def, f.measure_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f.mono.leftLim hxy)), smul_eq_mul] at h
  exact h

private lemma creditUpper (f : StieltjesFunction ℝ) {d : ℝ → ℝ} (hc : ContinuousOn d (Ici 0))
    (hm : StrictMonoOn d (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    {p : ℝ} (hpx : p ≤ f x) (hpy : p < leftLim (⇑f) y) :
    (p - leftLim (⇑f) y) * d y + credit f d y < (p - leftLim (⇑f) x) * d x + credit f d x := by
  have hlt := hm (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy.le)) hxy
  have hfy := f.mono.le_leftLim hxy
  have hi := (creditInt f hc hx y).mono_set Ioo_subset_Ico_self
  have hj : IntegrableOn (fun _ : ℝ => d y) (Ioo x y) f.measure :=
    integrableOn_const (by rw [f.measure_Ioo]; exact ENNReal.ofReal_ne_top)
  have hle := setIntegral_mono_on hi hj measurableSet_Ioo (fun s hs =>
    (hm (mem_Ici.mpr (hx.trans hs.1.le)) (mem_Ici.mpr (hx.trans hxy.le)) hs.2).le)
  have hs : p = f x → (∫ s in Ioo x y, d s ∂f.measure) < ∫ _ in Ioo x y, d y ∂f.measure := by
    intro e
    have hpos : f.measure (Ioo x y) ≠ 0 := by
      rw [f.measure_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (e ▸ hpy))).ne'
    have hn : NeZero (f.measure.restrict (Ioo x y)) := ⟨mt Measure.restrict_eq_zero.mp hpos⟩
    apply lt_of_le_of_ne hle
    intro he
    have diff : ∫ s in Ioo x y, d y - d s ∂f.measure = 0 := by
      rw [integral_sub hj hi, ← he, sub_self]
    have ha : ∀ᵐ s ∂f.measure.restrict (Ioo x y), d s < d y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hm (mem_Ici.mpr (hx.trans hs.1.le)) (mem_Ici.mpr (hx.trans hxy.le)) hs.2
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ha.mono fun _ h => sub_nonneg.mpr h.le) (hj.sub hi)).mp diff
    obtain ⟨s, h₁, h₂⟩ := (ha.and hz).exists
    exact h₁.ne' (sub_eq_zero.mp h₂)
  rw [setIntegral_const, measureReal_def, f.measure_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hfy), smul_eq_mul] at hle hs
  rw [creditDiff f hc hx hxy.le, openIntegral f hc hx hxy]
  rcases hpx.eq_or_lt with he|he
  · subst p
    linarith only [hs rfl]
  · linarith only [hle, mul_pos (sub_pos.mpr he) (sub_pos.mpr hlt)]

private def rent (hv : IsPrincipalPayoff v) (u : StatePayoff) (L : TechSpace) (p x : ℝ) : ℝ :=
  (p - staticBeliefInverse v L x) * spread u x +
    credit (invMono hv L).stieltjesFunction (spread u) x

private lemma rentOpt (hv : IsPrincipalPayoff v) {u : StatePayoff} (hu : u ∈ AgentPrefs v)
    (L : TechSpace) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : L.Lvl) :
    rent hv u L p x ≤ rent hv u L p (staticOpt v L p) ∧
      (rent hv u L p (staticOpt v L p) ≤ rent hv u L p x → (x : ℝ) ≤ staticOpt v L p) := by
  obtain ⟨hc, hm, _⟩ := spreadProps hv hu
  have hx := inRange L x.property
  have hy := inRange L (best hv L p).1.1
  have hψ := (firstReach hv L hy.2).2 ⟨hp, le_rfl⟩
  let f := (invMono hv L).stieltjesFunction
  rcases le_or_gt (x : ℝ) (staticOpt v L p) with h|h
  · refine ⟨?_, fun _ => h⟩
    have hd := hm.monotoneOn (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) h
    have hb := creditLower f hc hm hx.1 h
    rw [invLeft hv L hy.2, invLeft hv L hx.2] at hb
    unfold rent
    dsimp [f] at hb
    linarith only [hb, mul_nonneg (sub_nonneg.mpr hψ) (sub_nonneg.mpr hd)]
  · have ht : p < leftLim (⇑f) (x : ℝ) := by
      rw [invLeft hv L hx.2]
      exact invStrict hv L hx.2 h
    have hstrict := creditUpper f hc hm hy.1 h (invRight hv L hp.2) ht
    rw [invLeft hv L hx.2, invLeft hv L hy.2] at hstrict
    exact ⟨hstrict.le, fun he => (hstrict.not_ge he).elim⟩

private lemma netRent (hv : IsPrincipalPayoff v) {u : StatePayoff} (hu : u ∈ AgentPrefs v)
    (L : TechSpace) (x : L.Lvl) (p : ℝ) {Ω : Type*} (ω : Ω) :
    (u.ind p x : EReal) - staticTax v u L x ω = (rent hv u L p x : EReal) := by
  obtain ⟨hc, _, hz⟩ := spreadProps hv hu
  let f := (invMono hv L).stieltjesFunction
  have he : (∫ s in Ioo 0 (x : ℝ), spread u s ∂f.measure) = credit f (spread u) x := by
    unfold credit
    rcases (inRange L x.property).1.eq_or_lt with h|h
    · rw [← h]; simp
    · rw [openIntegral f hc le_rfl h, hz, mul_zero, add_zero]
  have hst : stieltjesOf (staticBeliefInverse v L) = f.measure := by
    unfold stieltjesOf
    rw [dif_pos (invMono hv L)]
  rw [staticTax, hst, ← EReal.coe_sub]
  apply congrArg Real.toEReal
  change u.ind p x - (u.ind (staticBeliefInverse v L x) x -
    (∫ s in Ioo 0 (x : ℝ), spread u s ∂f.measure)) = _
  rw [he, rent]
  simp only [spread, StatePayoff.ind, f]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {S : Setting M L}

private lemma staticSigma {F : Learning S} (hF : IsStaticLearning S F)
    {l : Ω → L.Lvl} (hl : IsStopLevel F.F l) : stopSigma F.F l = F.F L.bot := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro A h
    exact (iSup_le fun x => (hF x).le) _ h.1
  · intro A h
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(le_iSup F.F L.bot) _ h, fun x => ?_⟩
    apply MeasurableSet.inter ((hF x).ge _ h)
    simpa using IsStoppingTime.measurableSet_le hl x

private lemma levelMeas (F : Filtration L.Lvl ‹MeasurableSpace Ω›) {l : Ω → L.Lvl}
    (hl : IsStopLevel F l) : Measurable (fun ω => (l ω : ℝ)) := by
  apply measurable_of_Iic
  intro t
  by_cases h : (L.carrier ∩ Iic t).Nonempty
  · obtain ⟨x, hx, hm⟩ := (L.isCompact.inter_right isClosed_Iic).exists_isGreatest h
    let y : L.Lvl := ⟨x, hx.1⟩
    have e : (fun ω => (l ω : ℝ)) ⁻¹' Iic t = {ω | l ω ≤ y} := by
      ext ω
      change (l ω : ℝ) ≤ t ↔ (l ω : ℝ) ≤ x
      exact ⟨fun hw => hm ⟨(l ω).property, hw⟩, fun hw => hw.trans hx.2⟩
    rw [e]
    apply F.le y
    simpa using IsStoppingTime.measurableSet_le hl y
  · have e : (fun ω => (l ω : ℝ)) ⁻¹' Iic t = ∅ := by
      ext ω
      exact iff_false_intro (fun hw => h ⟨l ω, (l ω).property, hw⟩)
    rw [e]
    simp

private def posterior (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) : Ω → ℝ :=
  M.P[M.θ | F L.bot]

private lemma postRange (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) :
    ∀ᵐ ω ∂M.P, posterior M F ω ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure M.P := M.isProb
  have hb : ∀ ω, M.θ ω ∈ Icc (0 : ℝ) 1 := by
    intro ω; rcases M.θ_binary ω with h|h <;> simp [h]
  have hi : Integrable M.θ M.P := by
    refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2
  have lo : 0 ≤ᵐ[M.P] posterior M F := condExp_nonneg (Eventually.of_forall fun ω => (hb ω).1)
  have up := condExp_mono (m := F L.bot) hi (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω => (hb ω).2)
  rw [condExp_const (F.le _)] at up
  exact lo.and up

private def rule (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (ω : Ω) : L.Lvl :=
  ⟨staticOpt M.v L (posterior M F ω), (best M.hv L _).1.1⟩

private lemma ruleStops (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) :
    IsStopLevel F (rule M F) := by
  intro x
  have h : Measurable[F L.bot] (posterior M F) := stronglyMeasurable_condExp.measurable
  have h' : L.bot ≤ x := csInf_le L.isCompact.bddBelow x.property
  simp only [WithTop.coe_le_coe]
  apply F.mono h'
  change MeasurableSet[F L.bot] {ω | staticOpt M.v L (posterior M F ω) ≤ (x : ℝ)}
  exact measurableSet_le ((optMono M.hv L).measurable.comp h) measurable_const

private lemma expectation {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hn]
  simp [eExp, ← EReal.coe_neg, hn]

private lemma alongLevel (F : Filtration L.Lvl ‹MeasurableSpace Ω›) {l : Ω → L.Lvl}
    (hl : IsStopLevel F l) {g : ℝ → ℝ} (hg : ContinuousOn g L.carrier) (P : Measure Ω) :
    AEStronglyMeasurable (fun ω => g (l ω)) P ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, ‖g (l ω)‖ ≤ C := by
  have hm : Measurable l := (levelMeas F hl).subtype_mk
  have hc : Continuous (fun x : L.Lvl => g x) :=
    hg.comp_continuous continuous_subtype_val (fun x => x.property)
  obtain ⟨z, _, hz⟩ := L.isCompact.exists_isMaxOn L.nonempty hg.norm
  exact ⟨(hc.measurable.comp hm).aestronglyMeasurable, ‖g z‖,
    Eventually.of_forall fun ω => hz (l ω).property⟩

private lemma payInt {F : Learning S} (hF : IsStaticLearning S F) {l : Ω → L.Lvl}
    (hl : IsStopLevel F.F l) : Integrable (indRV M F.F M.v l) M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  obtain ⟨hg, _, hgb⟩ := alongLevel F.F hl (M.hv.good_C1.continuousOn.mono L.nonneg) M.P
  obtain ⟨hb, _, hbb⟩ := alongLevel F.F hl (M.hv.bad_C1.continuousOn.mono L.nonneg) M.P
  have hp : Integrable (belief M F.F l) M.P := integrable_condExp
  exact (hp.mul_bdd hg hgb).add (((integrable_const (1 : ℝ)).sub hp).mul_bdd hb hbb)

private lemma rentInt {F : Learning S} {l : Ω → L.Lvl} (hl : IsStopLevel F.F l)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    Integrable (fun ω => rent M.hv u L (posterior M F.F ω) (l ω)) M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  obtain ⟨hc, hm, hz⟩ := spreadProps M.hv hu
  have hlm := levelMeas F.F hl
  have hi : Integrable (fun ω => staticBeliefInverse M.v L (l ω)) M.P := by
    refine (integrable_const (1 : ℝ)).mono' (((invMono M.hv L).measurable.comp hlm).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    have h := invRange M.hv L (l ω)
    simp only [comp_apply, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  let f := (invMono M.hv L).stieltjesFunction
  have hcr := creditMono f hc hm hz
  have hj : Integrable (fun ω => credit f (spread u) (l ω)) M.P := by
    refine (integrable_const (credit f (spread u) L.top)).mono'
      ((hcr.measurable.comp hlm).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    have h := inRange L (l ω).property
    have h0 : credit f (spread u) 0 = 0 := by simp [credit]
    have hnonneg := h0.ge.trans (hcr h.1)
    simp only [comp_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hcr h.2
  obtain ⟨hd, _, hb⟩ := alongLevel F.F hl (hc.mono L.nonneg) M.P
  have hp : Integrable (posterior M F.F) M.P := integrable_condExp
  exact ((hp.sub hi).mul_bdd hd hb).add hj

private lemma rentObj {F : Learning S} (hF : IsStaticLearning S F) {l : Ω → L.Lvl}
    (hl : IsStopLevel F.F l) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    agentObj S F u (staticTax M.v u L) l =
      ((∫ ω, rent M.hv u L (posterior M F.F ω) (l ω) ∂M.P : ℝ) : EReal) := by
  rw [agentObj, ← expectation (rentInt hl hu)]
  congr 1
  funext ω
  rw [netRent M.hv hu, belief, staticSigma hF hl]
  rfl

private lemma agentBest {F : Learning S} (hF : IsStaticLearning S F)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    IsLStar S F u (staticTax M.v u L) (rule M F.F) := by
  let x := rule M F.F
  let W := fun l : Ω → L.Lvl => fun ω => rent M.hv u L (posterior M F.F ω) (l ω)
  have hs := ruleStops M F.F
  have hi (l) (hl : IsStopLevel F.F l) : Integrable (W l) M.P := rentInt hl hu
  have hle (l : Ω → L.Lvl) : W l ≤ᵐ[M.P] W x :=
    (postRange M F.F).mono fun ω hp => (rentOpt M.hv hu L hp (l ω)).1
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · intro l hl
    rw [rentObj hF hl hu, rentObj hF hs hu, EReal.coe_le_coe_iff]
    exact integral_mono_ae (hi l hl) (hi x hs) (hle l)
  · intro l hl
    have h := hl.2 _ hs
    rw [rentObj hF hs hu, rentObj hF hl.1 hu, EReal.coe_le_coe_iff] at h
    have hz : (∫ ω, (W x - W l) ω ∂M.P) = 0 := by
      simp only [Pi.sub_apply, integral_sub (hi x hs) (hi l hl.1)]
      exact sub_eq_zero.mpr (le_antisymm h (integral_mono_ae (hi l hl.1) (hi x hs) (hle l)))
    have hd := (integral_eq_zero_iff_of_nonneg_ae
      ((hle l).mono fun _ h => sub_nonneg.mpr h) ((hi x hs).sub (hi l hl.1))).mp hz
    filter_upwards [hd, postRange M F.F] with ω he hp
    exact (rentOpt M.hv hu L hp (l ω)).2 (sub_eq_zero.mp he).le

theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (F : Learning S) (hF : IsStaticLearning S F) :
    ((outcome S F u (staticTax M.v u L) : ℝ) : EReal) =
      ⨆ ℓ : Ω → L.Lvl, ⨆ (_ : IsStopLevel F.F ℓ), ((payVal M F.F M.v ℓ : ℝ) : EReal) := by
  have hstar := agentBest hF hu
  have he : ∃ l, IsLStar S F u (staticTax M.v u L) l := ⟨_, hstar⟩
  rw [outcome, if_pos he, lstar, dif_pos he]
  refine le_antisymm (le_iSup₂_of_le he.choose he.choose_spec.1.1 le_rfl) ?_
  refine iSup₂_le fun l hl => EReal.coe_le_coe_iff.mpr ?_
  refine integral_mono_ae (payInt hF hl) (payInt hF he.choose_spec.1.1) ?_
  filter_upwards [hstar.2 _ he.choose_spec.1, he.choose_spec.2 _ hstar.1] with ω hx hy
  have eq := le_antisymm hx hy
  unfold belief
  rw [staticSigma hF hl, staticSigma hF he.choose_spec.1.1, eq]
  exact (best M.hv L (posterior M F.F ω)).1.2 _ (l ω).property
