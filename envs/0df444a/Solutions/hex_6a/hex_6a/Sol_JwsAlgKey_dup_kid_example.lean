-- Prove2me | solution 1 for JwsAlgKey.dup_kid_example
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:48:04.2215+00:00
-- url     : https://prove2.me/submissions/83847a94-fb4f-406c-ac81-67c69a31260b

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_dup_kid_example :
    ¬ KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "RS256" 1 ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "HS256" 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hwf
    have := hwf ⟨1, "RS256"⟩ (by simp) ⟨1, "HS256"⟩ (by simp) rfl
    simp at this
  · exact ⟨by simp, ⟨1, "RS256"⟩, by simp, rfl, rfl, trivial⟩
  · exact ⟨by simp, ⟨1, "HS256"⟩, by simp, rfl, rfl, trivial⟩

end JwsAlgKey

open JwsAlgKey

theorem solution :
    ¬ KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "RS256" 1 ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "HS256" 1 :=
  JwsAlgKey.aux_main_dup_kid_example
