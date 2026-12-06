-- Prove2me | solution 1 for ssc_d1_packet_mode_width
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:09.000754+00:00
-- url     : https://prove2.me/submissions/0e683ea1-98a5-47d7-85e7-b3a605a590c1

import Definitions.hex_a7.hex_95.Def_SscPacketStorage
namespace PacketWidthProof
private theorem tag {r : ℕ} (c : Fin r→Fin r→ℕ) (g : Fin r) :
    Function.Injective (fun z : (Σ h : Fin r,Fin (c h g)) => (⟨z.1,⟨g,z.2⟩⟩ : Σ h,Ssc.D1.Incoming c h)) := by
  rintro ⟨h,x⟩ ⟨j,y⟩ eq
  cases eq
  rfl
end PacketWidthProof

theorem solution {K : Type} [Fintype K] [DecidableEq K] {n a r p m s : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (k : K) (ins : Fin m ≃ L.PacketIncoming p g k) (outs : Fin s ≃ L.PacketOutgoing p g k) :
    m≤2^(L.coord.val+1)*p ∧ s≤2^(L.coord.val+1)*p := by
  let address := Ssc.D1.modeAddress (L.modeEnds p)
  let input := fun i : Fin m => address ⟨g,(ins i).val⟩
  let output := fun i : Fin s => address ⟨(outs i).val.1,⟨g,(outs i).val.2⟩⟩
  have bound {j : ℕ} (f : Fin j→L.Addresses × Fin p) (inj : Function.Injective f) (owner : ∀ i, (f i).1.1=k) :
      j≤2^(L.coord.val+1)*p := by
    let narrow := fun i => ((f i).1.2,(f i).2)
    have unique : Function.Injective narrow := by
      intro x y eq
      apply inj
      have first : (f x).1.2=(f y).1.2 := congrArg (fun z : Fin (2^(L.coord.val+1)) × Fin p => z.1) eq
      have second : (f x).2=(f y).2 := congrArg (fun z : Fin (2^(L.coord.val+1)) × Fin p => z.2) eq
      exact Prod.ext (Prod.ext ((owner x).trans (owner y).symm) first) second
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective narrow unique
  constructor
  · apply bound input _ (fun i => (ins i).property)
    intro x y eq
    apply ins.injective
    apply Subtype.ext
    have h := address.injective eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · apply bound output _ (fun i => (outs i).property)
    intro x y eq
    apply outs.injective
    apply Subtype.ext
    exact PacketWidthProof.tag (L.counts p) g (address.injective eq)
