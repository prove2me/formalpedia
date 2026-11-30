-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.IO_famOf
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:01:25.21292+00:00
-- url     : https://prove2.me/submissions/8c0757d4-abdd-4af6-baaa-da14c8760bac

import Theorems.hex_56.hex_d1.Thm_Formalism_MainNotions_N_drows_le_dall
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean
import Theorems.hex_54.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_plF
import Theorems.hex_81.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_eq
import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Module NumberField IsDedekindDomain Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

section
variable {D : D7} (L : SizeData₂ D)

theorem aux_plOver (K : Type) [Field K] [NumberField K] (p : ℕ) (z : slopeLatticeData.FinPl K) :
    z ∈ LChain2.plOver K p ↔ LChain2.prBelow z = p := by
  have hfin : {w : slopeLatticeData.FinPl K | LChain2.prBelow w = p}.Finite := by
    have hne : ∀ w : slopeLatticeData.FinPl K, w.1 ≠ ⊥ := fun w =>
      Ring.ne_bot_of_isMaximal_of_not_isField w.2 (RingOfIntegers.not_isField K)
    by_cases hp : p = 0
    · refine Set.Finite.subset Set.finite_empty (fun w hw => ?_)
      have h0 : Ideal.absNorm (w.1.under ℤ) = 0 := by
        have hw' : LChain2.prBelow w = p := hw
        rw [hp] at hw'; exact hw'
      rw [Ideal.absNorm_eq_zero_iff] at h0
      have : w.1.IsPrime := w.2.isPrime
      exact absurd h0 (mt Ideal.eq_bot_of_comap_eq_bot (hne w))
    · have hI : (Ideal.span {((p : ℕ) : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
        simp [Ideal.span_singleton_eq_bot, hp]
      have hf := Ideal.finite_factors hI
      have hsub : {w : slopeLatticeData.FinPl K | LChain2.prBelow w = p} ⊆
          (fun w : slopeLatticeData.FinPl K => (⟨w.1, w.2.isPrime, hne w⟩ : HeightOneSpectrum (𝓞 K))) ⁻¹'
            {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 K)}} := by
        intro w hw
        have h1 : (Ideal.absNorm (w.1.under ℤ) : ℤ) ∈ w.1.under ℤ := Ideal.absNorm_mem _
        have hw' : Ideal.absNorm (w.1.under ℤ) = p := hw
        rw [hw'] at h1
        have h2 : ((p : ℕ) : 𝓞 K) ∈ w.1 := by
          have := Ideal.mem_comap.mp h1
          simpa using this
        show w.1 ∣ Ideal.span {((p : ℕ) : 𝓞 K)}
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact h2
      refine Set.Finite.subset (hf.preimage ?_) hsub
      intro a _ b _ h
      exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  unfold LChain2.plOver
  rw [dif_pos hfin, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem aux_mem_SOf (z : slopeLatticeData.FinPl D.what₂.LL) : z ∈ SOf L ↔ LChain2.prBelow z ∈ prOf L := by
  unfold SOf
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [aux_plOver] at hz
    rw [hz]; exact hp
  · intro h
    exact ⟨_, h, (aux_plOver _ _ z).mpr rfl⟩

theorem aux_plB_plF (w : D.what₂.places.Pl) : plB D (plF D w) = w := by
  unfold plB plF
  exact D.plEq.symm_apply_apply w

theorem aux_plF_plB (z : slopeLatticeData.FinPl D.what₂.LL) : plF D (plB D z) = z := by
  apply Subtype.ext
  unfold plF plB
  simp only [Equiv.apply_symm_apply]

theorem aux_mem_plF (w : D.what₂.places.Pl) : plF D w ∈ SOf L ↔ D.what₂.places.resChar w ∈ prOf L := by
  rw [aux_mem_SOf, FamRec.prBelow_plF]

theorem aux_supp_mem {w : D.what₂.places.Pl} (hw : w ∈ L.supp) : plF D w ∈ SOf L := by
  rw [aux_mem_plF]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)

theorem aux_not_supp {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : plB D z ∉ L.supp := by
  intro h
  have := aux_supp_mem L h
  rw [aux_plF_plB] at this
  exact hz this

theorem aux_sg_off (u : D.what₂.Word) {w : D.what₂.places.Pl} (hw : w ∉ L.supp) : L.sg u w = 0 := by
  unfold SizeData₂.sg
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h1 : L.gainD j w = 0 := by
    unfold SizeData₂.gainD
    split_ifs
    · rfl
    · exact L.gain_supp j w hw
  rw [h1, L.F_supp j w hw, L.E_supp u j w hw]; ring

theorem aux_sgZ (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    sgZ L u z = ⌊DV.ur D (plB D z) (L.sg u (plB D z))⌋ := by
  unfold sgZ
  rw [Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · rw [aux_sg_off L u (aux_not_supp L h)]
    simp [DV.ur]

theorem aux_tauZ (z : slopeLatticeData.FinPl D.what₂.LL) :
    tauZ L z = ⌊DV.ur D (plB D z) (L.tau (plB D z))⌋ := by
  unfold tauZ
  rw [Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · rw [L.tau_supp _ (aux_not_supp L h)]
    simp [DV.ur]

theorem aux_tau_nat (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (tauZ L z : ℝ) = (D.what₂.places.ramIdx (plB D z) : ℝ) * L.tau (plB D z) := by
  obtain ⟨n, hn⟩ := hτ (plB D z)
  rw [aux_tauZ]
  unfold DV.ur
  rw [hn, ← Nat.cast_mul, Int.floor_natCast]
  push_cast; ring


theorem aux_ramE (z : slopeLatticeData.FinPl D.what₂.LL) :
    LChain2.ramE z = (D.what₂.places.ramIdx (plB D z) : ℝ) := by
  have h : D.what₂.places.ramIdx (plB D z) = z.1.ramificationIdx ℤ := by
    rw [D.ram_eq]
    show (D.plEq (plB D z)).asIdeal.ramificationIdx ℤ = z.1.ramificationIdx ℤ
    have : (D.plEq (plB D z)).asIdeal = z.1 := congrArg Subtype.val (aux_plF_plB z)
    rw [this]
  unfold LChain2.ramE
  rw [h]

theorem aux_ramE_pos (z : slopeLatticeData.FinPl D.what₂.LL) : 0 < LChain2.ramE z := by
  unfold LChain2.ramE
  have : z.1.IsPrime := z.2.isPrime
  have h := Ideal.ramificationIdx_pos (R := ℤ) z.1
  exact_mod_cast h

theorem aux_lE (z : slopeLatticeData.FinPl D.what₂.LL) :
    LChain2.lE z = SizeData₂.lwP (D := D) (plB D z) * (D.what₂.places.ramIdx (plB D z) : ℝ) := by
  unfold LChain2.lE
  rw [aux_ramE]
  congr 1
  have : (D.plEq (plB D z)).asIdeal = z.1 := congrArg Subtype.val (aux_plF_plB z)
  unfold SizeData₂.lwP Formalism.BasicNotions.lw slopeLatticeData.ell
  rw [this]

theorem aux_sum (g : D.what₂.places.Pl → ℝ) (hg : ∀ w, w ∉ L.supp → g w = 0) :
    2 * ∑ z ∈ SOf L, LChain2.lE z * g (plB D z) = ∑ w ∈ L.supp, SizeData₂.sz w (g w) := by
  have h1 : ∀ z ∈ SOf L, LChain2.lE z * g (plB D z)
      = (fun w => SizeData₂.lwP (D := D) w * (D.what₂.places.ramIdx w : ℝ) * g w) (plB D z) := by
    intro z _; rw [aux_lE]
  rw [Finset.sum_congr rfl h1]
  have hinj : ∀ a ∈ L.supp, ∀ b ∈ L.supp, plF D a = plF D b → a = b := by
    intro a _ b _ h
    have := congrArg (plB D) h
    rwa [aux_plB_plF, aux_plB_plF] at this
  have hsub : L.supp.image (plF D) ⊆ SOf L := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact aux_supp_mem L hw
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj, Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [aux_plB_plF]
    unfold SizeData₂.sz; ring
  · intro z _ hz
    have : plB D z ∉ L.supp := fun h => hz (Finset.mem_image.mpr ⟨_, h, aux_plF_plB z⟩)
    simp only [hg _ this, mul_zero]

theorem aux_fin (m : ℕ) (f : ℕ → ℝ) : ∑ j : Fin m, f (j.val + 1) = ∑ j ∈ Finset.Icc 1 m, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1))]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem aux_div (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) :
    ((tauZ L z : ℤ) : ℝ) / LChain2.ramE z = L.tau (plB D z) := by
  rw [aux_tau_nat L hτ, aux_ramE, mul_div_cancel_left₀]
  rw [← aux_ramE]; exact (aux_ramE_pos z).ne'

theorem aux_sgR_le (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    ((sgZ L u z : ℤ) : ℝ) / LChain2.ramE z ≤ L.sg u (plB D z) := by
  rw [div_le_iff₀ (aux_ramE_pos z), aux_sgZ, aux_ramE]
  refine (Int.floor_le _).trans_eq ?_
  unfold DV.ur; ring

theorem aux_sgw (m : ℕ) (hm : D.R.m = m) (A : Mx D) (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (famOf L m A).sgw u z = L.sg u (plB D z) := by
  show ∑ j : Fin m, (L.gainD (j.val + 1) (plB D z) + L.F (j.val + 1) (plB D z) - L.E u (j.val + 1) (plB D z)) = _
  rw [aux_fin m (fun j => L.gainD j (plB D z) + L.F j (plB D z) - L.E u j (plB D z))]
  unfold SizeData₂.sg SizeData₂.lifts
  rw [hm]


theorem aux_inj : ∀ a ∈ L.supp, ∀ b ∈ L.supp, plF D a = plF D b → a = b := by
  intro a _ b _ h
  have := congrArg (plB D) h
  rwa [aux_plB_plF, aux_plB_plF] at this

theorem aux_tauZ_nonneg (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) : 0 ≤ tauZ L z := by
  have h := aux_tau_nat L hτ z
  obtain ⟨n, hn⟩ := hτ (plB D z)
  have : (0:ℝ) ≤ (tauZ L z : ℝ) := by rw [h, hn]; positivity
  exact_mod_cast this


theorem aux_prime (z : slopeLatticeData.FinPl D.what₂.LL) : (LChain2.prBelow z).Prime := by
  have h0 : z.1 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField z.2 (RingOfIntegers.not_isField D.what₂.LL)
  have : z.1.IsPrime := z.2.isPrime
  have hu0 : z.1.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot h0
  have hup : (z.1.under ℤ).IsPrime := Ideal.IsPrime.under ℤ z.1
  unfold LChain2.prBelow
  set J := z.1.under ℤ with hJ
  have hg : J = Ideal.span {Submodule.IsPrincipal.generator J} := (Ideal.span_singleton_generator J).symm
  have hne : Submodule.IsPrincipal.generator J ≠ 0 := by
    intro h
    apply hu0
    rw [hg, h]; simp
  have hpr : Prime (Submodule.IsPrincipal.generator J) := by
    rw [← Ideal.span_singleton_prime hne, ← hg]; exact hup
  rw [hg, Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply]
  exact Int.prime_iff_natAbs_prime.mp hpr

theorem aux_IO (m : ℕ) (A : Mx D) (hio : IoPrime L) :
    (famOf L m A).IO = ∑ w ∈ L.supp, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.io w := by
  classical
  show ∑ p ∈ (SOf L).image LChain2.prBelow, Real.log (p : ℝ) * ioPr L p = _
  have hmaps : ∀ w ∈ L.supp, D.what₂.places.resChar w ∈ (SOf L).image LChain2.prBelow := by
    intro w hw
    exact Finset.mem_image.mpr ⟨plF D w, aux_supp_mem L hw, FamRec.prBelow_plF D w⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  set p := LChain2.prBelow z with hpz
  have hpp : p.Prime := aux_prime z
  have hex : ∃ w : D.what₂.places.Pl, D.what₂.places.resChar w = p := ⟨plB D z, (FamRec.prBelow_eq D z).symm⟩
  have hioPr : ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = p → L.io w = ioPr L p := by
    intro w hw
    unfold ioPr
    rw [dif_pos hex]
    exact hio w hex.choose (hw.trans hex.choose_spec.symm)
  have inner : ∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = p),
        SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.io w
      = (∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = p),
        SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) * ioPr L p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [hioPr w (Finset.mem_filter.mp hw).2]
  rw [inner]
  by_cases h0 : ioPr L p = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    have hfull : ∀ w, w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = p) ↔ D.what₂.places.resChar w = p := by
      intro w
      rw [Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      by_contra hn
      exact h0 ((hioPr w h).symm.trans (L.io_supp w hn))
    exact (Formalism.BasicNotions.factEtaMean D p hpp _ hfull).symm

theorem aux_NpE : NprimeEq := by
  intro D L m A hdef u
  show HermitianLatticesTheory.idealSmul ((slopeLatticeData.idealPow (-(sgZ L u)) :
      FractionalIdeal (nonZeroDivisors (𝓞 D.what₂.LL)) D.what₂.LL) : Submodule (𝓞 D.what₂.LL) D.what₂.LL) (L.NuLat u)
    = (D.div.Nu u).L
  have h : slopeLatticeData.idealPow (-(sgZ L u)) = DV.Iu D L u := by
    have hsupp : (-(sgZ L u)).support ⊆ SOf L := by
      intro z hz
      rw [Finsupp.support_neg, Finsupp.mem_support_iff] at hz
      by_contra h
      apply hz
      unfold sgZ
      rw [Finsupp.onFinset_apply, if_neg h]
    have hsub : L.supp.image (plF D) ⊆ SOf L := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact aux_supp_mem L hw
    unfold slopeLatticeData.idealPow DV.Iu
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => zpow_zero _), ← Finset.prod_subset hsub,
      Finset.prod_image (aux_inj L)]
    · refine Finset.prod_congr rfl (fun w _ => ?_)
      rw [Finsupp.neg_apply, aux_sgZ, aux_plB_plF]
      rfl
    · intro z _ hz
      have h : plB D z ∉ L.supp := fun h => hz (Finset.mem_image.mpr ⟨_, h, aux_plF_plB z⟩)
      rw [Finsupp.neg_apply, aux_sgZ, aux_sg_off L u h]
      simp [DV.ur]
  rw [h, hdef u]
  rfl

theorem aux_Fo (m : ℕ) (hm : D.R.m = m) (A : Mx D) : (famOf L m A).Fo = L.Fo := by
  show 2 * ∑ j : Fin m, ∑ z ∈ SOf L, LChain2.lE z * L.F (j.val + 1) (plB D z) = _
  rw [Finset.mul_sum, aux_fin m (fun j => 2 * ∑ z ∈ SOf L, LChain2.lE z * L.F j (plB D z))]
  unfold SizeData₂.Fo SizeData₂.lifts
  rw [hm]
  exact Finset.sum_congr rfl (fun j _ => aux_sum L (L.F j) (L.F_supp j))

theorem aux_EeJ (m : ℕ) (A : Mx D) (u : D.what₂.Word) (j : Fin m) :
    (famOf L m A).EeJ u j = ∑ w ∈ L.supp, SizeData₂.sz w (L.E u (j.val + 1) w) := by
  show 2 * ∑ z ∈ SOf L, LChain2.lE z * L.E u (j.val + 1) (plB D z) = _
  exact aux_sum L (L.E u (j.val + 1)) (L.E_supp u _)

theorem aux_Ta (m : ℕ) (A : Mx D) (hτ : TauNat L) : (famOf L m A).Ta = ∑ w ∈ L.supp, SizeData₂.sz w (L.tau w) := by
  show 2 * ∑ z ∈ SOf L, LChain2.lE z * (((tauZ L z : ℤ) : ℝ) / LChain2.ramE z) = _
  have h : ∀ z ∈ SOf L, LChain2.lE z * (((tauZ L z : ℤ) : ℝ) / LChain2.ramE z) = LChain2.lE z * L.tau (plB D z) :=
    fun z _ => by rw [aux_div L hτ]
  rw [Finset.sum_congr rfl h]
  exact aux_sum L L.tau L.tau_supp

theorem aux_Ga (m : ℕ) (hm : D.R.m = m) (A : Mx D) (hτ : TauNat L) : (famOf L m A).Ga = L.Ga := by
  have h2 : ∀ z ∈ SOf L, LChain2.lE z * ((∑ j : Fin m, L.gainD (j.val + 1) (plB D z)) -
        ((tauZ L z : ℤ) : ℝ) / LChain2.ramE z)
      = LChain2.lE z * (fun w => (∑ j ∈ Finset.Icc 1 D.R.m, L.gainD j w) - L.tau w) (plB D z) := by
    intro z _
    rw [aux_div L hτ, aux_fin m (fun j => L.gainD j (plB D z)), hm]
  show 2 * ∑ z ∈ SOf L, LChain2.lE z * ((∑ j : Fin m, L.gainD (j.val + 1) (plB D z)) -
        ((tauZ L z : ℤ) : ℝ) / LChain2.ramE z) = _
  rw [Finset.sum_congr rfl h2]
  have hoff : ∀ w, w ∉ L.supp → (∑ j ∈ Finset.Icc 1 D.R.m, L.gainD j w) - L.tau w = 0 := by
    intro w hw
    have h1 : ∀ j, L.gainD j w = 0 := by
      intro j; unfold SizeData₂.gainD; split_ifs
      · rfl
      · exact L.gain_supp j w hw
    rw [L.tau_supp w hw]
    simp [h1]
  rw [aux_sum L (fun w => (∑ j ∈ Finset.Icc 1 D.R.m, L.gainD j w) - L.tau w) hoff]
  unfold SizeData₂.Ga SizeData₂.lifts
  rfl

theorem aux_localTie : FieldwiseLocalAgreement := by
  intro D L m A hm hdef hfull hτ hio hD
  have hN := aux_NpE D L m A hdef
  refine ⟨fun u => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => aux_EeJ L m A u j⟩, ?_, ?_, aux_Fo L m hm A,
    aux_Ga L m hm A hτ, aux_Ta L m A hτ, aux_IO L m A hio, ?_⟩
  · show (Fintype.card (D.div.Nu u).ι : ℝ) = ((D.div.Nu u).rank : ℝ)
    have h : (D.div.Nu u).rank = Fintype.card (D.div.Nu u).ι := by
      unfold HLat.rank Formalism.HN.rkK
      rw [(hfull u).2, finrank_top]
      exact Module.finrank_eq_card_basis (D.div.Nu u).b
    rw [h]
  · rfl
  · rw [hN u]; rfl
  · rw [hN u]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show 1 - (Fintype.card D.div.RR.ι : ℝ) / (Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) : ℝ)
        = D.what₂.delp
    have h1 : Fintype.card D.div.RR.ι = D.what₂.Drows :=
      (Module.finrank_eq_card_basis D.div.RR.b).symm.trans D.RRV_finrank
    have hle : D.what₂.Drows ≤ D.what₂.Dall := Formalism.MainNotions.N.drows_le_dall D
    have h2 : Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) = D.what₂.Dall := by
      rw [Fintype.card_sum, h1, Fintype.card_fin]; omega
    rw [h1, h2, D.what₂.D_eq]
    have : (D.what₂.Dall : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD)
    field_simp
    ring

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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
theorem _root_.solution (hio : IoPrime L) :
    (famOf L m A).IO = ∑ w ∈ L.supp, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.io w  := by
  exact aux_IO L m A hio

