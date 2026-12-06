-- Prove2me | solution 1 for ssc_container_fingerprint_stream
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.408892+00:00
-- url     : https://prove2.me/submissions/82590535-6c9c-4c37-9109-0831aebc384b

import Definitions.hex_84.hex_00.Def_SscShrinkBudget
import Definitions.hex_a2.hex_69.Def_SscFamilyStream

open Ssc

theorem solution {m ell d : ℕ} (F : Family m) (down : Downward F) (hd : 0<d)
    (few : (small F ell).card<d^ell) :
    let G := small F ell
    let q := min m (ell*d)
    let xs := (FamilyCursor.stream G).map (Shrink.output G q)
    xs.length=G.card ∧ xs.length<d^ell ∧
      (∀C∈xs,C.card<2*ell*d) ∧ ∀S∈F,∃C∈xs,S⊆C := by
  intro G q xs
  obtain ⟨elements,_,size⟩ := FamilyCursor.allMembers G (FamilyCursor.smallDown F ell down)
  have has (T : Finset (Fin m)) : T∈FamilyCursor.stream G ↔ T∈G := by
    exact (List.mem_toFinset (l:=FamilyCursor.stream G) (a:=T)).symm.trans (by rw [elements])
  have len : xs.length=G.card := by change (List.map _ _).length=_; rw [List.length_map,size]
  refine ⟨len,len ▸ few,?_,?_⟩
  · intro C hc
    obtain ⟨X,inL,rfl⟩ := List.mem_map.mp hc
    exact (Shrink.fingerprint F down X (Finset.mem_filter.mp ((has X).1 inL)).1 hd few).2.2
  · intro S hs
    let w := Shrink.atRound G q S m
    obtain ⟨represented,keep,_⟩ := Shrink.fingerprint F down S hs hd few
    exact ⟨_,List.mem_map.mpr ⟨w.1,(has _).2 represented,rfl⟩,keep⟩
