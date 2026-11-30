-- Prove2me | solution 1 for UpperTheory.V.HV.hostComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:14:55.322703+00:00
-- url     : https://prove2.me/submissions/dae75580-1c13-4633-85c4-72be680bbe8a

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ProjFacts
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_25.hex_eb.Thm_UpperTheory_V_HV_compAlg
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_22.hex_b9.Thm_UpperTheory_V_HV_projFacts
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
private theorem pow_eq_one_of {O : Type} [CommRing O] {N : ℕ} (χ : DirichletCharacter O N) (m : ℕ)
    (H : ∀ u : (ZMod N)ˣ, χ.toUnitHom u ^ m = 1) : χ ^ m = 1 := by
  refine MulChar.ext fun u => ?_
  have hu := congrArg Units.val (H u)
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at hu
  rw [MulChar.pow_apply_coe, hu, MulChar.one_apply_coe]
private theorem unitHom_pow_orderOf {O : Type} [CommRing O] {N : ℕ} (χ : DirichletCharacter O N) (u : (ZMod N)ˣ) :
    χ.toUnitHom u ^ orderOf χ = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← MulChar.pow_apply_coe, pow_orderOf_eq_one,
    MulChar.one_apply_coe, Units.val_one]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ →
      orderOf ψ ∣ 2 ^ (h.ex + 1) * h.o ∧ 0 < orderOf ψ ∧ ∀ r, r.Prime → r ≠ 2 →
        orderOf (comp r ψ) ∣ 2 * h.o ∧ (r ∣ h.q → orderOf (comp r ψ) ∣ h.o) ∧ (¬ r ∣ h.q → comp r ψ ^ 2 = 1) ∧ (¬ r ∣ h.N → comp r ψ = 1) := by
  intro h O _ _ ψ hψ
  have hI := hostIndex h
  have ho : 0 < h.o := hI.2.2.2.1
  have hmemK : ∀ x ∈ h.H, ψ.toUnitHom x = 1 := fun x hx => MonoidHom.mem_ker.mp (hψ hx)
  have hA : ψ ^ (2 ^ (h.ex + 1) * h.o) = 1 :=
    pow_eq_one_of ψ _ (fun u => by
      rw [← map_pow]
      exact hmemK _ (hI.2.2.2.2.2.2.2.2.2 u))
  refine ⟨orderOf_dvd_of_pow_eq_one hA,
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hA) (Nat.mul_pos (pow_pos two_pos _) ho), ?_⟩
  intro r hr hr2
  have facts := projFacts h.N r hr
  have hca := compAlg O h.N r hr
  have cu : ∀ u, (comp r ψ).toUnitHom u = ψ.toUnitHom (proj r h.N u) := hca.1 ψ
  have off : ∀ (M : ℕ) (hM : M ∣ h.N), ¬ r ∣ M → ∀ u, ZMod.unitsMap hM (proj r h.N u) = 1 :=
    facts.2.2.2.2.2.2.2.1
  have n2 : ¬ r ∣ 2 ^ (h.ex + 2) := fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))
  have sq : ¬ r ∣ h.q → comp r ψ ^ 2 = 1 := by
    intro hq
    refine pow_eq_one_of _ 2 (fun u => ?_)
    rw [cu, ← map_pow]
    apply hmemK
    simp only [Host.H, Subgroup.mem_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Subgroup.mem_comap, map_pow, off _ (Host.two_pow_dvd h) n2 u, one_pow]
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_comap, map_pow, off _ (Host.q_dvd h) hq u, one_pow]
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_comap, map_pow]
      exact ⟨_, rfl⟩
    · rw [Subgroup.mem_comap, map_pow]
      exact ⟨_, rfl⟩
  have hcop := h.pair.2.2.2.2
  have dq : r ∣ h.q → comp r ψ ^ h.o = 1 := by
    intro hq
    have nq1 : ¬ r ∣ h.q1 := fun hd =>
      hr.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left hd _) hcop) hq)
    have nd : ¬ r ∣ h.d := fun hd =>
      hr.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_right hd _) hcop) hq)
    refine pow_eq_one_of _ h.o (fun u => ?_)
    rw [cu, ← map_pow]
    apply hmemK
    simp only [Host.H, Subgroup.mem_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Subgroup.mem_comap, map_pow, off _ (Host.two_pow_dvd h) n2 u, one_pow]
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_comap, MonoidHom.mem_ker, map_pow, map_pow]
      exact unitHom_pow_orderOf _ _
    · rw [Subgroup.mem_comap, map_pow, off _ (Host.host_q1_dvd_N h) nq1 u, one_pow]
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_comap, map_pow, off _ (Host.d_dvd h) nd u, one_pow]
      exact Subgroup.one_mem _
  refine ⟨?_, fun hq => orderOf_dvd_of_pow_eq_one (dq hq), sq, (hca.2.2.2.2.2.1 ψ).2.2.1⟩
  by_cases hq : r ∣ h.q
  · exact (orderOf_dvd_of_pow_eq_one (dq hq)).trans (dvd_mul_left _ _)
  · exact (orderOf_dvd_of_pow_eq_one (sq hq)).trans (dvd_mul_right _ _)
end UpperTheory.V.HV
