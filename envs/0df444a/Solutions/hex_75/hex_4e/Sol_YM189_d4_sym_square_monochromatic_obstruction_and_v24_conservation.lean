-- Prove2me | solution 1 for YM189.d4_sym_square_monochromatic_obstruction_and_v24_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:07:22.338864+00:00
-- url     : https://prove2.me/submissions/a5d6bca1-4930-4e96-b5ba-d5c2ee22ef2b

theorem solution :
    -- Monochromatic 90-deg squares per site (and on L=4 torus with 128 sites):
    (6 + 6 + 6 = 18) ∧
    (128 * 6 = 768) ∧
    (768 + 768 + 768 = 2304) ∧
    -- Per-link neighborhood & weight budgets (cleared by 3 where needed):
    (8 * 2 = 16) ∧
    (6 * 3 = 18) ∧
    (8 * 2 * 2 * 3 + 6 * 3 * 1 = 38 * 3) ∧
    (8 * 2 * 3 + 6 * 1 = 18 * 3) ∧
    -- V_24 vertex-star block (|V|=24, k_cov=2):
    (24 * 8 / 2 = 96) ∧
    (24 * 6 / 2 = 72) ∧
    (96 * 1 * 2 * 3 + 72 * 2 * 1 = 240 * 3) ∧
    (240 = 24 * 10) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
