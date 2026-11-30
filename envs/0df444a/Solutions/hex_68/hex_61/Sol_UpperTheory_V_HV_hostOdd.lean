-- Prove2me | solution 1 for UpperTheory.V.HV.hostOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:23.624887+00:00
-- url     : https://prove2.me/submissions/7f82a008-5db7-484d-9bbd-f15d1988825c

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_cc.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrdProjNDvd
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_25.hex_eb.Thm_UpperTheory_V_HV_compAlg
import Theorems.hex_1d.hex_1f.Thm_UpperTheory_V_HV_compCond
import Theorems.hex_dd.hex_1b.Thm_UpperTheory_V_HV_compOrd
import Theorems.hex_bf.hex_8a.Thm_UpperTheory_V_HV_dirichletPrimeToLPart_mul_lPowerPart
import Theorems.hex_48.hex_2d.Thm_UpperTheory_V_HV_hostComp
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_5d.hex_f1.Thm_UpperTheory_V_HV_hostTh1
import Theorems.hex_11.hex_b7.Thm_UpperTheory_V_HV_partOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem eq_one_of_odd {Γ : Type} [Monoid Γ] {x : Γ} {k m : ℕ} (h1 : orderOf x ∣ 2 ^ k) (h2 : orderOf x ∣ m)
    (hm : Odd m) : x = 1 := by
  have hc : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  have h3 : orderOf x ∣ Nat.gcd (2 ^ k) m := Nat.dvd_gcd h1 h2
  rw [hc.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h3
  exact h3
private theorem cond_dvd (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N) (hψ : h.IsChar ψ)
    (h2 : comp 2 ψ = 1) (ho : ∀ p, p.Prime → p = h.q1 ∨ p = h.d → ∃ m, Odd m ∧ orderOf (comp p ψ) ∣ m) :
    ψ.conductor ∣ h.q := by
  have hN : h.N ≠ 0 := NeZero.ne _
  obtain ⟨-, -, -, -, -, hpf, hpow, hq1, hd, -⟩ := hostIndex h
  rw [(compCond O h.N ψ 2 Nat.prime_two).2.2.2.2.2 h.q h.q_dvd]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ h.N := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨hcond, hone, -⟩ := compCond O h.N ψ p hpp
  have c1 : comp p ψ = 1 → (comp p ψ).conductor = 1 := fun e => by
    rw [hcond, Nat.factorization_eq_zero_of_not_dvd (hone.mp e), pow_zero]
  by_cases h2p : p = 2
  · subst h2p
    rw [c1 h2]
    exact one_dvd _
  have hf : ψ.conductor.factorization p ≤ h.N.factorization p :=
    (Nat.factorization_le_iff_dvd ψ.conductor_ne_zero hN).mpr ψ.conductor_dvd_level p
  have hdvdp : (comp p ψ).conductor ∣ p ^ h.N.factorization p := by
    rw [hcond]
    exact Nat.pow_dvd_pow p hf
  have key : p = h.q1 ∨ p = h.d → (comp p ψ).conductor ∣ h.q := by
    intro hpe
    have hpp1 : p ^ h.N.factorization p = p := by
      rcases hpe with rfl | rfl
      exacts [hq1, hd]
    rw [hpp1] at hdvdp
    by_cases hpq : p ∣ h.q
    · exact hdvdp.trans hpq
    · obtain ⟨m, hm, hmd⟩ := ho p hpp hpe
      have hsq : comp p ψ ^ 2 = 1 := ((hostComp h O ψ hψ).2.2 p hpp h2p).2.2.1 hpq
      have e : comp p ψ = 1 :=
        eq_one_of_odd (k := 1) (by simpa using orderOf_dvd_of_pow_eq_one hsq) hmd hm
      rw [c1 e]
      exact one_dvd _
  by_cases hpe : p = h.q1 ∨ p = h.d
  · exact key hpe
  push_neg at hpe
  rcases (hpf p hpp).mp hpN with h2' | hpq | hq1' | hd'
  · exact absurd h2' h2p
  · rw [hpow p hpp h2p hpe.1 hpe.2] at hdvdp
    exact hdvdp.trans (Nat.ordProj_dvd _ _)
  · exact absurd hq1' hpe.1
  · exact absurd hd' hpe.2
private theorem comp_two_eq_one (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (ψ : DirichletCharacter O N)
    (ho : Odd (orderOf ψ)) : comp 2 ψ = 1 := by
  obtain ⟨k, hk⟩ := (compOrd O N ψ 2 Nat.prime_two).2.1
  have hd : orderOf (comp 2 ψ) ∣ orderOf ψ := ((compAlg O N 2 Nat.prime_two).2.2.2.2.2.1 ψ).2.1
  exact eq_one_of_odd (k := k) (hk ▸ dvd_refl _) hd ho
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ →
      (Odd (orderOf ψ) → orderOf ψ ∣ ordCompl[2] h.o ∧ psi2 ψ = 1 ∧ c2 ψ = 0 ∧ Odd ψ.conductor ∧ ψ.conductor ∣ h.q) ∧
      ∀ l, l.Prime → l ≠ 2 → l ≠ h.q1 → l ≠ h.d → Odd (orderOf (chiP l ψ)) → ψ.conductor ∣ h.q ∧ psi2 ψ = 1 := by
  intro h O _ _ ψ hψ
  obtain ⟨hord, hpos, -⟩ := hostComp h O ψ hψ
  refine ⟨fun hodd => ?_, fun l hl hl2 hlq1 hld hodd => ?_⟩
  · have h2 : comp 2 ψ = 1 := comp_two_eq_one O h.N ψ hodd
    have hcd : ψ.conductor ∣ h.q := cond_dvd h O ψ hψ h2
      (fun p hp _ => ⟨orderOf ψ, hodd, ((compAlg O h.N p hp).2.2.2.2.2.1 ψ).2.1⟩)
    obtain ⟨hc2eq, hone2, -⟩ := compCond O h.N ψ 2 Nat.prime_two
    have hnd : ¬ 2 ∣ ψ.conductor := hone2.mp h2
    refine ⟨?_, h2, ?_, ?_, hcd⟩
    · have hco : Nat.Coprime (orderOf ψ) (2 ^ (h.ex + 1)) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
      have hdo : orderOf ψ ∣ h.o := hco.dvd_of_dvd_mul_left hord
      exact Nat.dvd_ordCompl_of_dvd_not_dvd hdo (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
    · show (comp 2 ψ).conductor.factorization 2 = 0
      rw [hc2eq, Nat.factorization_eq_zero_of_not_dvd hnd]
      simp
    · rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
  · obtain ⟨-, -, -, -, -, -, hc2chi, -, -, hcomp_eq, -⟩ := hostTh1 h O ψ hψ l hl hl2
    have hpsi : psi2 ψ = 1 := by
      rw [← hc2chi]
      exact comp_two_eq_one O h.N _ hodd
    refine ⟨cond_dvd h O ψ hψ hpsi ?_, hpsi⟩
    intro p hp hpe
    have hpl : p ≠ l := by
      rcases hpe with rfl | rfl
      exacts [hlq1.symm, hld.symm]
    obtain ⟨hkap, -⟩ := partOrd _ l hl ψ hpos
    refine ⟨orderOf (chiP l ψ) * l ^ (orderOf ψ).factorization l,
      Odd.mul hodd (Odd.pow (hl.odd_of_ne_two hl2)), ?_⟩
    have e : comp p ψ = comp p (th0 l ψ) * comp p (kap l ψ) := by
      rw [← (compAlg O h.N p hp).2.1, dirichletPrimeToLPart_mul_lPowerPart]
    rw [e]
    refine (Commute.all _ _).orderOf_mul_dvd_mul_orderOf.trans (Nat.mul_dvd_mul ?_ ?_)
    · rw [← hcomp_eq p hp hpl]
      exact ((compAlg O h.N p hp).2.2.2.2.2.1 _).2.1
    · have hk := ((compAlg O h.N p hp).2.2.2.2.2.1 (kap l ψ)).2.1
      rw [show kap l ψ = lPart l ψ from rfl, hkap] at hk
      exact hk
end UpperTheory.V.HV
