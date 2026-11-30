-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.discrete_local_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:31:23.220089+00:00
-- url     : https://prove2.me/submissions/9d8b16d6-0f3a-4471-a138-7aca8fb325fc

import Theorems.hex_40.hex_bb.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_kkt_rounding
import Theorems.hex_7b.hex_7c.Thm_NetworkEquilibriumCLS_LinearNash_grid_localopt
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_cf.hex_b9.Thm_CookPvsNP_polyTimeComputable_pairFst
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces quadraticSearch ConstrSOSP.LocalOpt := by
  obtain ⟨ε, dec, hε, hdec, hround⟩ := quadratic_kkt_rounding
  obtain ⟨f, g, hf, hg, hfg⟩ := grid_localopt ε hε
  obtain ⟨fst, hfst, hfst_eq⟩ := CookPvsNP.polyTimeComputable_pairFst Bool Bool
  have hpair := CookPvsNP.polyTimeComputable_tagged_pair fst g hfst hg
  have hD := CookPvsNP.polyTimeComputable_comp _ dec hpair hdec
  refine ⟨f, _, hf, hD, ?_⟩
  rintro s ⟨m, hm, p, rfl⟩
  have hpos := (hround m hm p).1
  refine ⟨(hfg m hm p hpos).1, fun t ht => ?_⟩
  have happrox := (hfg m hm p hpos).2 t ht
  have key := (hround m hm p).2 _ happrox
  simp only [Function.comp_apply]
  rw [hfst_eq]
  exact key
