-- Prove2me | solution 1 for ssc_ham_sparsification_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:56.313329+00:00
-- url     : https://prove2.me/submissions/75f9cca2-4c6b-4d30-b7cc-cd2aedd55f9c

import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_10.hex_97.Def_SscHamStream
import Theorems.hex_f0.hex_a4.Thm_ssc_ham_stream_capacity

open Ssc Ssc.D1 Ssc.WordCode Ssc.TapeTask Ssc.HamStream

theorem solution (V : TapeTask.Program) (v : ℕ) (alu : BinaryMagnitude.Sound) :
    ∃e,∀{m n l q B cost : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G : Finset (Fin m)) (env seed : List Bool)
      (f : FamilyFold.Update m) (valid : List Bool→Prop),
      2≤B → (HamMasks.context src dst G).length≤B → env.length≤B → m≤B → l≤B → q≤B →
      0<cost → valid seed → (∀a,valid a → a.length≤B) →
      (∀C∈parts src dst G l q,∀a,valid a → valid (f a C) ∧
        Executes V v B cost (threeWords env (SetMask.write C) a) (threeWords env (SetMask.write C) (f a C))) →
      let g := (small (family src dst G) l).card
      let cfg := config src dst G l q env
      let out := (parts src dst G l q).foldl f seed
      Executes (SparseFold.program (HamCheckRun.program alu) V alu) e B (g^2*2^costBits n m l+g*cost)
        (threeWords cfg (SetMask.write (∅:Finset (Fin m))) seed) (threeWords cfg [] out) ∧ valid out := by
  obtain ⟨h,member⟩ := HamCheckRun.run alu
  obtain ⟨e,stream⟩ := SparseFold.run (HamCheckRun.program alu) V h v alu
  refine ⟨e,?_⟩
  intro m n l q B cost src dst root G env seed f valid big cf ef mf lf qf pos begin_ acc visitor g cfg out
  let ctx := HamMasks.context src dst G
  let F := family src dst G
  obtain ⟨down,empty,_,_⟩ := ssc_ham_stream_capacity src dst root G
  have oracle : CursorTask.Oracle (HamCheckRun.program alu) h B (2^costBits n m l) ctx F l := by
    intro S within
    have tr := member ctx (SetMask.write S) big (RecursiveDriver.fit3 cf (by simpa [SetMask.write] using mf) (Nat.zero_le _))
    have output : decide (S∈F)=HamCheck.member ctx (SetMask.write S) := by apply Bool.eq_iff_iff.mpr;simp [F,family,ctx]
    rw [output]
    exact weaken tr (by omega) le_rfl (Nat.pow_le_pow_right (by decide) (oracleWidth src dst G S l within))
  apply stream ctx env seed F l q f valid big cf ef mf lf qf (Nat.two_pow_pos _) pos down empty begin_ acc oracle
  have all_ := FamilyCursor.allMembers (small F l) (FamilyCursor.smallDown F l down)
  intro X hx a ha
  have listed : X∈FamilyCursor.stream (small F l) := List.mem_toFinset.mp (by rw [all_.1];exact hx)
  exact visitor _ (List.mem_map.mpr ⟨X,listed,rfl⟩) a ha
