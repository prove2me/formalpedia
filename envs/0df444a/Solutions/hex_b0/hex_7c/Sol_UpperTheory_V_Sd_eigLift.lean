-- Prove2me | solution 1 for UpperTheory.V.Sd.eigLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:23.380581+00:00
-- url     : https://prove2.me/submissions/4971a9de-4e94-41c6-81b1-d3852002a567

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_cb.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_DelSerre
import Definitions.hex_ba.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HeckeEx
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_d1.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EigLift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_86.hex_ac.Thm_UpperTheory_Reformulated_B_hecke_existence_heckeEx
import Theorems.hex_a4.hex_8c.Thm_UpperTheory_V_Sd_delSerre
import Theorems.hex_be.hex_4f.Thm_UpperTheory_V_Sd_finDim
import Theorems.hex_af.hex_2e.Thm_UpperTheory_V_Sd_heckeEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open Formalism.ConjugateSelfDual CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af
open scoped MatrixGroups ModularForm
noncomputable section
namespace UpperTheory.V.Sd
private theorem norm_chi {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (a : ZMod N) : ‖ι.symm (χ a)‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hn : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
    have h1 : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have h2 : ‖ι.symm (χ (u : ZMod N))‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h2
    exact h2.le
  · rw [MulChar.map_nonunit χ ha, map_zero, norm_zero]
    exact zero_le_one
private theorem fT_apply {K : Type} [Field K] (p : ℕ) (e : K) (c : ℕ → K) (n : ℕ) :
    fT p e c n = c (p * n) + e * (if p ∣ n then c (n / p) else 0) := rfl
private theorem fT_comm {K : Type} [Field K] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (e e' : K)
    (c : ℕ → K) : fT p e (fT q e' c) = fT q e' (fT p e c) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hqp : ∀ n, q ∣ p * n ↔ q ∣ n := fun n =>
    ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => h.mul_left p⟩
  have hpq' : ∀ n, p ∣ q * n ↔ p ∣ n := fun n =>
    ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => h.mul_left q⟩
  have hdiv1 : ∀ n, p ∣ n → (q ∣ n / p ↔ q ∣ n) := by
    rintro n ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k hp.pos, hqp]
  have hdiv2 : ∀ n, q ∣ n → (p ∣ n / q ↔ p ∣ n) := by
    rintro n ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k hq.pos, hpq']
  funext n
  simp only [fT_apply, hqp, hpq']
  rw [show q * (p * n) = p * (q * n) by ring]
  by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n
  · simp only [hp', hq', (hdiv1 n hp').2 hq', (hdiv2 n hq').2 hp', if_true]
    rw [Nat.mul_div_assoc p hq', Nat.mul_div_assoc q hp', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      mul_comm q p]
    ring
  · have : ¬ q ∣ n / p := fun h => hq' ((hdiv1 n hp').1 h)
    simp only [hp', hq', this, if_true, if_false, mul_zero, add_zero]
    rw [Nat.mul_div_assoc q hp']
  · have : ¬ p ∣ n / q := fun h => hp' ((hdiv2 n hq').1 h)
    simp only [hp', hq', this, if_true, if_false, mul_zero, add_zero]
    rw [Nat.mul_div_assoc p hq']
  · simp only [hp', hq', if_false, mul_zero, add_zero]
private theorem eq_zero_of_eig {K : Type} [Field K] (e b : Nat.Primes → K) (c : ℕ → K) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h : ∀ p : Nat.Primes, fT p.1 (e p) c = b p • c) : c = 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih' : ∀ m < n, c m = 0 := fun m hm => by simpa using ih m hm
    rw [Pi.zero_apply]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact h0
      · exact h1
    · have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm
          omega
        · exact h
      have hm_lt : m < n := by
        have := hpp.two_le
        nlinarith
      have key := congr_fun (h ⟨n.minFac, hpp⟩) m
      simp only [fT_apply, Pi.smul_apply, smul_eq_mul] at key
      have hz : (if n.minFac ∣ m then c (m / n.minFac) else 0) = 0 := by
        split_ifs
        · exact ih' _ (lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt)
        · rfl
      rw [ih' m hm_lt, hz, mul_zero, add_zero, mul_zero] at key
      rw [hm]
      exact key
private theorem Phi_apply {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (N : ℕ) (k : ℤ) (g : CuspForm (Gamma1 N) k) (n : ℕ) :
    Phi ι N k g n = if n = 0 then 0 else ι.symm (coef g n) := rfl
private theorem fT_Phi {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (N : ℕ) (k : ℤ) (g : CuspForm (Gamma1 N) k)
    {p : ℕ} (hp : p.Prime) (e : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    fT p (ι.symm e) (Phi ι N k g) n = ι.symm (coef g (p * n) + e * (if p ∣ n then coef g (n / p) else 0)) := by
  rw [fT_apply, Phi_apply, if_neg (Nat.mul_ne_zero hp.ne_zero (by omega))]
  split_ifs with h
  · rw [Phi_apply, if_neg (Nat.div_pos (Nat.le_of_dvd hn h) hp.pos).ne', map_add, map_mul]
  · simp
end UpperTheory.V.Sd
end
end

set_option autoImplicit false
open Formalism.ConjugateSelfDual CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af
open scoped MatrixGroups ModularForm
noncomputable section
open UpperTheory.V.Sd
namespace UpperTheory.V.Sd
theorem _root_.solution :
    UpperTheory.V.Sd.EigLift := by
  unfold EigLift
  intro l _ ι N k _ hk χ f hchar hint hone a hA
  haveI : FiniteDimensional ℂ (CuspForm (Gamma1 N) (k : ℤ)) := (finDim N k).1
  let V : Submodule (Qbar l) (ℕ → Qbar l) := (chSub N k χ).map (Phi ι N k)
  have hV : FiniteDimensional (Qbar l) V := by
    have : (chSub N k χ).FG := Module.Finite.iff_fg.mp inferInstance
    exact Module.Finite.iff_fg.mpr (this.map _)
  have hstab : ∀ p : Nat.Primes, ∀ v ∈ V, fT p.1 (ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1))) v ∈ V := by
    intro p v hv
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨g', hg'c, hg'⟩ := heckeEx N k hk χ g hg p.1 p.2
    refine Submodule.mem_map.mpr ⟨g', hg'c, ?_⟩
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Phi_apply, fT_apply]
    · rw [fT_Phi ι N k g p.2 _ hn, Phi_apply, if_neg hn.ne', hg' n hn]
  let T : Nat.Primes → Module.End (Qbar l) V := fun p =>
    (fT p.1 (ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1)))).restrict (hstab p)
  have hT : ∀ p (v : V), ((T p v : V) : ℕ → Qbar l) =
      fT p.1 (ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1))) v := fun p v => rfl
  have hep : ∀ p : Nat.Primes, ‖ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1))‖ ≤ 1 := by
    intro p
    have h1 : ‖ι.symm (χ (p.1 : ZMod N))‖ ≤ 1 := norm_chi ι χ _
    have h2 : ‖ι.symm ((p.1 : ℂ) ^ (k - 1))‖ ≤ 1 := by
      rw [map_pow ι.symm, map_natCast ι.symm, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    rw [map_mul ι.symm, norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  have hcomm : ∀ i j : Nat.Primes, T i * T j = T j * T i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · refine LinearMap.ext fun v => Subtype.ext ?_
      show fT i.1 _ (fT j.1 _ (v : ℕ → Qbar l)) = fT j.1 _ (fT i.1 _ (v : ℕ → Qbar l))
      exact fT_comm i.2 j.2 (fun h => hij (Subtype.ext h)) _ _ _
  have hbd : ∀ j (v : V), (∀ n, ‖(v : ℕ → Qbar l) n‖ ≤ 1) → ∀ n, ‖((T j v : V) : ℕ → Qbar l) n‖ ≤ 1 := by
    intro j v hv n
    rw [hT, fT_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv _) ?_)
    rw [norm_mul]
    refine mul_le_one₀ (hep j) (norm_nonneg _) ?_
    split_ifs
    · exact hv _
    · simp
  have hbd' : ∀ j (v : V), (∀ n, ‖(v : ℕ → Qbar l) n‖ < 1) → ∀ n, ‖((T j v : V) : ℕ → Qbar l) n‖ < 1 := by
    intro j v hv n
    rw [hT, fT_apply]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hv _) ?_)
    rw [norm_mul]
    split_ifs
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hep j)) (hv _)
    · simp
  have hfmem : (f : CuspForm (Gamma1 N) (k : ℤ)) ∈ chSub N k χ := hchar
  let F : V := ⟨Phi ι N k f, Submodule.mem_map_of_mem hfmem⟩
  have hF : ((F : V) : ℕ → Qbar l) = Phi ι N k f := rfl
  have hf1 : ∀ n, ‖((F : V) : ℕ → Qbar l) n‖ ≤ 1 := by
    intro n
    rw [hF, Phi_apply]
    split_ifs
    · simp
    · exact hint n
  have hf2 : ∃ n, ‖((F : V) : ℕ → Qbar l) n‖ = 1 := ⟨1, by rw [hF, Phi_apply, if_neg one_ne_zero]; exact hone⟩
  have hcong : ∀ (j : Nat.Primes) n, ‖((T j F : V) : ℕ → Qbar l) n - ι.symm (a j.1) * ((F : V) : ℕ → Qbar l) n‖ < 1 := by
    intro j n
    rw [hT, hF]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Phi_apply, fT_apply]
    · rw [fT_Phi ι N k f j.2 _ hn, Phi_apply, if_neg hn.ne', ← map_mul, ← map_sub]
      exact (hA j.1 j.2).2 n hn
  obtain ⟨h, b, hne, -, heig, hclose⟩ := delSerre l ℕ Nat.Primes V hV T hcomm hbd hbd' F
    (fun p => ι.symm (a p.1)) hf1 hf2 (fun p => (hA p.1 p.2).1) hcong
  obtain ⟨g0, hg0, hPg⟩ := Submodule.mem_map.mp h.2
  have heig' : ∀ p : Nat.Primes,
      fT p.1 (ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1))) (Phi ι N k g0) = b p • Phi ι N k g0 := by
    intro p
    have := congr_arg Subtype.val (heig p)
    rw [hT, Submodule.coe_smul] at this
    rw [hPg]
    exact this
  have hc1 : coef g0 1 ≠ 0 := by
    intro hz
    apply hne
    have hzero : Phi ι N k g0 = 0 :=
      eq_zero_of_eig (fun p => ι.symm (χ p.1 * (p.1 : ℂ) ^ (k - 1))) b _
        (by rw [Phi_apply, if_pos rfl])
        (by rw [Phi_apply, if_neg one_ne_zero, hz, map_zero]) heig'
    exact Subtype.ext (by rw [Submodule.coe_zero, ← hPg, hzero])
  have hrel : ∀ p (hp : p.Prime) n, 1 ≤ n →
      coef g0 (p * n) + χ p * (p : ℂ) ^ (k - 1) * (if p ∣ n then coef g0 (n / p) else 0)
        = ι (b ⟨p, hp⟩) * coef g0 n := by
    intro p hp n hn
    have := congr_fun (heig' ⟨p, hp⟩) n
    dsimp only at this
    rw [fT_Phi ι N k g0 hp _ hn, Pi.smul_apply, Phi_apply, if_neg (show n ≠ 0 by omega), smul_eq_mul] at this
    apply ι.symm.injective
    rw [this, map_mul, RingEquiv.symm_apply_apply]
  set c := coef g0 1 with hcdef
  have hp1 : ∀ p (hp : p.Prime), coef g0 p = ι (b ⟨p, hp⟩) * c := by
    intro p hp
    have := hrel p hp 1 le_rfl
    rwa [mul_one, if_neg (fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)), mul_zero, add_zero] at this
  have hcanc : ∀ x : ℂ, c⁻¹ * (x * c) = x := fun x => by
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hc1, mul_one]
  let G : CuspForm (Gamma1 N) (k : ℤ) := c⁻¹ • g0
  have hGc : ∀ n, coef G n = c⁻¹ * coef g0 n := fun n => coef_smul _ _ _
  refine ⟨⟨G, (chSub N k χ).smul_mem _ hg0, ?_, ?_⟩, ?_⟩
  · rw [hGc]
    exact inv_mul_cancel₀ hc1
  · intro p hp
    unfold IsEigAt
    intro n hn
    have := hrel p hp n hn
    simp only [hGc]
    rw [hp1 p hp, hcanc]
    split_ifs at this ⊢
    · linear_combination c⁻¹ * this
    · linear_combination c⁻¹ * this
  · intro p hp
    show ‖ι.symm (coef G p - a p)‖ < 1
    rw [hGc, hp1 p hp, hcanc, map_sub, RingEquiv.symm_apply_apply]
    exact hclose ⟨p, hp⟩
end UpperTheory.V.Sd
