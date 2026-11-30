-- Prove2me | solution 1 for Autoconvolutions.Blocks.coeff_cap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T11:55:47.269959+00:00
-- url     : https://prove2.me/submissions/4da61468-ac71-4567-85e2-5a1ad0f6ad0e

module
public import Definitions.hex_af.hex_90.Def_Autoconvolutions_BlockExpansion
public import Definitions.hex_cb.hex_b9.Def_Autoconvolutions_Occupancy
public import Definitions.hex_5a.hex_7e.Def_Autoconvolutions_Estimate
public import Definitions.hex_9c.hex_d9.Def_Autoconvolutions_Flat
public import Definitions.hex_4a.hex_8e.Def_Autoconvolutions_Coefficients
public import Theorems.hex_1a.hex_e0.Thm_Autoconvolutions_Blocks_eval_gen_one
public import Theorems.hex_a3.hex_b8.Thm_Autoconvolutions_Blocks_expand_level
public import Theorems.hex_51.hex_da.Thm_Autoconvolutions_Blocks_mem_rows
public import Theorems.hex_2f.hex_2f.Thm_Autoconvolutions_Blocks_rowKey_determines_level
public import Theorems.hex_80.hex_ab.Thm_Autoconvolutions_Construction_card_evenAlphabet
public import Theorems.hex_a5.hex_e5.Thm_Autoconvolutions_Construction_card_oddAlphabet
public import Theorems.hex_d4.hex_d9.Thm_Autoconvolutions_Construction_family_sq
public import Theorems.hex_95.hex_62.Thm_Autoconvolutions_Digits_multinomial_le_fact
public import Theorems.hex_c2.hex_21.Thm_Autoconvolutions_Estimate_height_mono
public import Theorems.hex_e2.hex_c6.Thm_Autoconvolutions_Estimate_height_pos
public import Theorems.hex_ba.hex_c4.Thm_Autoconvolutions_Flat_B_coeff_le_one
public import Theorems.hex_db.hex_fd.Thm_Autoconvolutions_Flat_B_coeff_zero
attribute [local simp] Autoconvolutions.Blocks.eval_gen_one
attribute [local simp] Autoconvolutions.Construction.card_evenAlphabet
attribute [local simp] Autoconvolutions.Construction.card_oddAlphabet


section
@[expose] public section
open Finset Polynomial
open scoped BigOperators
namespace Autoconvolutions.Blocks
private theorem mem_tickets {m n K D : ℕ} {I J : Finset (Fin m)} {t : Ticket m} :
    t ∈ tickets I J n K D ↔ t.1 ≤ 2*K ∧ t.2 ∈ rows I J (2*n-t.1) (2*n+t.1) D := by
  simp only [tickets, mem_sigma, mem_range, Nat.lt_succ_iff]
private theorem square_expansion {m n K D : ℕ} (I J : Finset (Fin m))
    (hK : K < n) (hD : 4*n < D) :
    (Construction.family Flat.P (gen D I) (gen D J) n K)^2 =
    ∑ t ∈ tickets I J n K D, monomial (rowKey D t.2) (weight I J K t) := by
  classical
  rw [Construction.family_sq _ _ _ hK.le, tickets, Finset.sum_sigma]
  apply sum_congr rfl
  intro s hs
  change (gen D I)^(2*n-s) * (gen D J)^(2*n+s) * Flat.B K s = _
  apply expand_level
  intro h hh
  have hs' := mem_range.mp hs
  exact Flat.B_coeff_zero (by omega)
private theorem ticket_injective {m n K D : ℕ} {I J : Finset (Fin m)}
    (hd : Disjoint I J) (hK : K < n) (hD : 4*n < D)
    {t t' : Ticket m} (ht : t ∈ tickets I J n K D) (ht' : t' ∈ tickets I J n K D)
    (he : rowKey D t.2 = rowKey D t'.2) : t = t' := by
  obtain ⟨s,r⟩ := t
  obtain ⟨s',r'⟩ := t'
  obtain ⟨hs,hr⟩ := mem_tickets.mp ht
  obtain ⟨hs',hr'⟩ := mem_tickets.mp ht'
  dsimp at hs hs' hr hr' he
  obtain ⟨h₁,h₂⟩ := rowKey_determines_level (by omega) hd (by omega) (by omega) hD hr hr' he
  subst s'
  subst r'
  rfl
private theorem coeff_on_ticket {m n K D : ℕ} {I J : Finset (Fin m)}
    (hd : Disjoint I J) (hK : K < n) (hD : 4*n < D)
    {t : Ticket m} (ht : t ∈ tickets I J n K D) :
    ((Construction.family Flat.P (gen D I) (gen D J) n K)^2).coeff (rowKey D t.2) =
    weight I J K t := by
  classical
  rw [square_expansion I J hK hD, Polynomial.finsetSum_coeff, sum_eq_single_of_mem t ht]
  · exact Polynomial.coeff_monomial_same _ _
  · intro u hu hne
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hne (ticket_injective hd hK hD hu ht h.symm))
end Autoconvolutions.Blocks
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset Polynomial
open scoped BigOperators
open Autoconvolutions Autoconvolutions.Blocks
namespace Autoconvolutions.Blocks
theorem _root_.solution {m n K D : ℕ} (I J : Finset (Fin m))
    (hd : Disjoint I J) (hK : K < n) (hD : 4*n < D) (x : ℕ) :
    ((Construction.family Flat.P (gen D I) (gen D J) n K)^2).coeff x ≤
      Estimate.height n (2*K) := by
  classical
  by_cases hx : ∃ t ∈ tickets I J n K D, rowKey D t.2 = x
  · obtain ⟨t,ht,rfl⟩ := hx
    rw [coeff_on_ticket hd hK hD ht]
    obtain ⟨hs,hr⟩ := mem_tickets.mp ht
    obtain ⟨ha,hb,_⟩ := mem_rows.mp hr
    have hleft : (Nat.multinomial I t.2.1.1 : ℝ) ≤ ((2*n-t.1).factorial : ℝ) := by
      exact_mod_cast ((Finset.mem_piAntidiag.mp ha).1 ▸ Digits.multinomial_le_fact I t.2.1.1)
    have hright : (Nat.multinomial J t.2.1.2 : ℝ) ≤ ((2*n+t.1).factorial : ℝ) := by
      exact_mod_cast ((Finset.mem_piAntidiag.mp hb).1 ▸ Digits.multinomial_le_fact J t.2.1.2)
    calc
      weight I J K t ≤ (Nat.multinomial I t.2.1.1 : ℝ) * Nat.multinomial J t.2.1.2 := by
        unfold weight
        exact mul_le_of_le_one_right (by positivity) (Flat.B_coeff_le_one ..)
      _ ≤ Estimate.height n t.1 := mul_le_mul hleft hright (by positivity) (by positivity)
      _ ≤ _ := Estimate.height_mono hs (by omega)
  · have hz : ((Construction.family Flat.P (gen D I) (gen D J) n K)^2).coeff x = 0 := by
      rw [square_expansion I J hK hD, Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun t ht => Polynomial.coeff_monomial_of_ne _
        (fun e => hx ⟨t,ht,e.symm⟩)
    rw [hz]
    exact (Estimate.height_pos ..).le
end Autoconvolutions.Blocks
