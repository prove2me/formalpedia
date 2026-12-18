-- Prove2me | solution 1 for OptCorrEqEFG.three_player_threshold_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:37.413346+00:00
-- url     : https://prove2.me/submissions/519bacfd-d380-4c2f-859a-2cb8ab67feaa

import Theorems.hex_3f.hex_e9.Thm_OptCorrEqEFG_write_three_player_tree
import Theorems.hex_55.hex_37.Thm_OptCorrEqEFG_three_player_tree_correct
open OptCorrEqEFG OptCorrEqEFG.ThreePlayer HZFixp.Main FixpReciprocal OnlineCRS.Combine
set_option autoImplicit false

private theorem bit_inj {s t : List Sym}
    (h : s.flatMap EFGData.symBits = t.flatMap EFGData.symBits) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [EFGData.symBits]
  | cons a s ih =>
    cases t with
    | nil => simp [EFGData.symBits] at h
    | cons b t =>
      simp only [List.flatMap_cons,EFGData.symBits,List.cons_append,List.nil_append,List.cons.injEq] at h
      have det : ∀ a b : Fin 4, decide (2 ≤ a.val) = decide (2 ≤ b.val) → decide (a.val%2=1) = decide (b.val%2=1) → a=b := by decide
      have he := det a b h.1 h.2.1
      exact congrArg₂ List.cons he (ih h.2.2)

private theorem efg_prefix : PrefixFree EFGData.encData := by
  rintro ⟨n,a,v⟩ ⟨m,b,w⟩ x y h
  simp only [EFGData.encData,List.append_assoc] at h
  obtain ⟨hn,ht⟩ := fNat_prefixFree h
  obtain ⟨ha,ht'⟩ := fNat_prefixFree.fList.fList ht
  obtain ⟨hv,hs⟩ := EFGData.encNode_prefixFree.fList ht'
  cases hn;cases ha;cases hv;exact ⟨rfl,hs⟩

private theorem enc_inj : Function.Injective ThrData.encBool := by
  rintro ⟨g,u,q⟩ ⟨d,v,r⟩ h
  have hh := bit_inj h
  change (EFGData.encData g ++ fList fRat u ++ fRat q) =
    EFGData.encData d ++ fList fRat v ++ fRat r at hh
  simp only [List.append_assoc] at hh
  obtain ⟨hg,ht⟩ := efg_prefix hh
  obtain ⟨hu,hq⟩ := fRat_prefixFree.fList ht
  have hr := fRat_prefixFree.injective hq
  cases hg;cases hu;cases hr;rfl

private theorem nonempty_code (d : ThrData) : d.encBool ≠ [] := by
  have hn : FixpReciprocal.fNat d.game.n ≠ [] := by
    simp [FixpReciprocal.fNat,FixpReciprocal.frame]
  intro h
  have he : d.encSym = [] := bit_inj (t:=[]) h
  simp only [ThrData.encSym,EFGData.encData,List.append_eq_nil_iff] at he
  exact hn he.1.1.1.1

theorem solution : CookPvsNP.PolyReducible welfareLanguage (thrLang ThresholdNash) := by
  obtain ⟨f,hf,hgood,hbad⟩ := write_three_player_tree
  refine ⟨f,hf,?_⟩
  intro w
  constructor
  · rintro ⟨D,q,rfl,hw⟩
    obtain ⟨hv,he⟩ := three_player_tree_correct D q
    exact ⟨⟨_,hv⟩,(hgood D q).symm,he.mpr hw⟩
  · rintro ⟨x,hx,hn⟩
    by_cases h : ∃ (D : NashInst) (q : ℚ), w = (encNashData D.1 ++ fRat q).flatMap EFGData.symBits
    · obtain ⟨D,q,rfl⟩ := h
      rw [hgood] at hx
      obtain ⟨hv,he⟩ := three_player_tree_correct D q
      have hxe : x = ⟨_,hv⟩ := Subtype.ext (enc_inj hx)
      exact ⟨D,q,rfl,he.mp (hxe ▸ hn)⟩
    · exact (nonempty_code x.1 (hx.trans (hbad w h))).elim
