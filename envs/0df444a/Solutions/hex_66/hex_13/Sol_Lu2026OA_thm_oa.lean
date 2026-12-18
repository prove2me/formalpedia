-- Prove2me | solution 1 for Lu2026OA.thm_oa
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:41:41.018298+00:00
-- url     : https://prove2.me/submissions/c4c9e3d0-f12f-4dd4-b348-27402ab23796

import Theorems.hex_64.hex_35.Thm_Lu2026OA_cor_cyclic
import Theorems.hex_3b.hex_00.Thm_Lu2026OA_lem_field
import Theorems.hex_29.hex_98.Thm_Lu2026OA_lem_product
import Theorems.hex_b3.hex_3c.Thm_Lu2026OA_lem_array
import Theorems.hex_62.hex_65.Thm_Lu2026OA_no_oa_three

open Lu2026OA

private lemma odd_group (v : ℕ) (ho : Odd v) (hv : 5 ≤ v) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = v ∧ HasDMAdder G := by
  by_cases h9 : 9 ∣ v
  case neg =>
    have : NeZero v := ⟨by omega⟩
    exact ⟨ZMod v, inferInstance, inferInstance, ZMod.card v, (cor_cyclic v (by omega) h9).mpr ⟨ho,hv⟩⟩
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) 3 (by decide)
  have ha : 2 ≤ a := by
    by_contra! hh
    interval_cases a
    · simp at h9; omega
    · rw [pow_one] at h9; omega
  have h3 : 4 ≤ 3^a := le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) ha)
  let K := GaloisField 3 a
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 a (by omega)
  have hd := lem_field K (by omega)
  by_cases he : u = 1
  · rw [he, mul_one]; exact ⟨K, inferInstance, inferInstance, hc, hd⟩
  have hou := (Nat.odd_mul.mp ho).2
  have hu5 : 5 ≤ u := by have := Nat.odd_iff.mp hou; omega
  have : NeZero u := ⟨by omega⟩
  have hdu := (cor_cyclic u (by omega) (by omega)).mpr ⟨hou,hu5⟩
  exact ⟨K × ZMod u, inferInstance, inferInstance, by rw [Fintype.card_prod,hc,ZMod.card],
    lem_product _ _ hd hdu⟩

private lemma resolve (v : ℕ) (ho : Odd v) (hv : 5 ≤ v) : HasResolvableOA 6 v := by
  obtain ⟨G,ag,ft,hcard,D,w,hD,hw⟩ := odd_group v ho hv
  obtain ⟨ha,hres⟩ := lem_array D w hD hw
  obtain ⟨cls,hcls⟩ := hres (by rwa [hcard])
  let e := Fintype.equivFinOfCardEq hcard
  let row : Fin (v^3) ≃ G × G × G := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_prod,hcard];ring : Fintype.card (G × G × G) = v^3)).symm
  let ce : G × G ≃ Fin (v^2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,hcard,sq])
  refine ⟨fun i j => e (arrayOf D w (row i) j), ?_,fun i => ce (cls (row i)), ?_⟩
  · intro c hc
    exact ((Equiv.piCongrRight (fun _ : Fin 3 => e)).bijective.comp (ha c hc)).comp row.bijective
  intro c j x
  obtain ⟨r,⟨hc,hx⟩,unique⟩ := hcls (ce.symm c) j (e.symm x)
  refine ⟨row.symm r,by simp [hc,hx],fun k hk => ?_⟩
  apply row.injective
  rw [Equiv.apply_symm_apply]
  exact unique _ ⟨ce.eq_symm_apply.mpr hk.1,e.eq_symm_apply.mpr hk.2⟩

theorem solution (v : ℕ) (hodd : Odd v) (hv : 1 < v) :
    (HasOA 3 6 v ↔ 5 ≤ v) ∧ (5 ≤ v → HasResolvableOA 6 v) := by
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,resolve v hodd⟩
  · by_contra! hlt
    have eq : v = 3 := by rw [Nat.odd_iff] at hodd;omega
    exact no_oa_three (eq ▸ h)
  · obtain ⟨A,hA,_⟩ := resolve v hodd h
    exact ⟨A,hA⟩
