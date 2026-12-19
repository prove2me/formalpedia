-- Prove2me | solution 1 for JwsAlgKey.one_alg_per_key
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:43:45.090981+00:00
-- url     : https://prove2.me/submissions/93cdc95b-8679-4ba8-90ac-dabaa4c942d0

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_one_alg_per_key {Alg KeyId : Type} (cfg : Config Alg KeyId) (hwf : KeysWF cfg)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg alg' : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) (h' : accepts cfg op alg' kid) : alg = alg' := by
  obtain ⟨_, k, hk, hkid, halg, _⟩ := h
  obtain ⟨_, k', hk', hkid', halg', _⟩ := h'
  have := hwf k hk k' hk' (hkid.trans hkid'.symm)
  rw [← halg, ← halg', this]

end JwsAlgKey

open JwsAlgKey

theorem solution {Alg KeyId : Type} (cfg : Config Alg KeyId) (hwf : KeysWF cfg)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg alg' : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) (h' : accepts cfg op alg' kid) : alg = alg' :=
  JwsAlgKey.aux_main_one_alg_per_key cfg hwf op alg alg' kid h h'
