-- Prove2me | solution 1 for LefebvreVariations.condorcet_domain_four_alternatives_max_nine
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:43:46.620929+00:00
-- url     : https://prove2.me/submissions/197facdc-cbbf-465c-8ccc-94fa0b358e10

import Mathlib

open Finset

namespace Fish

/-- A ranking as a base-4 number; digit `a` is the rank of alternative `a`. -/
def code (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (σ 0 : ℕ) + 4 * (σ 1 : ℕ) + 16 * (σ 2 : ℕ) + 64 * (σ 3 : ℕ)

def dig (n : ℕ) (a : Fin 4) : ℕ := n / 4 ^ (a : ℕ) % 4

theorem dig_code (σ : Equiv.Perm (Fin 4)) (a : Fin 4) : dig (code σ) a = σ a := by
  have h0 := (σ 0).isLt; have h1 := (σ 1).isLt; have h2 := (σ 2).isLt; have h3 := (σ 3).isLt
  fin_cases a <;> simp [dig, code] <;> omega

def ltB (n : ℕ) (a b : Fin 4) : ℕ := if dig n a < dig n b then 1 else 0

def majB (x y z : ℕ) (a b : Fin 4) : Bool := decide (2 ≤ ltB x a b + ltB y a b + ltB z a b)

/-- The three rankings with codes `x y z` have a majority cycle. -/
def cycC (x y z : ℕ) : Bool :=
  (List.finRange 4).any fun a => (List.finRange 4).any fun b => (List.finRange 4).any fun c =>
    majB x y z a b && majB x y z b c && majB x y z c a

theorem card_lt (p : Fin 3 → Equiv.Perm (Fin 4)) (a b : Fin 4) :
    (univ.filter (fun v : Fin 3 => p v a < p v b)).card =
      ltB (code (p 0)) a b + ltB (code (p 1)) a b + ltB (code (p 2)) a b := by
  rw [card_filter, Fin.sum_univ_three]
  simp only [ltB, dig_code, Fin.lt_def]

theorem cyc_iff (p : Fin 3 → Equiv.Perm (Fin 4)) :
    (∃ a b c : Fin 4,
      2 ≤ (univ.filter (fun v : Fin 3 => p v a < p v b)).card ∧
      2 ≤ (univ.filter (fun v : Fin 3 => p v b < p v c)).card ∧
      2 ≤ (univ.filter (fun v : Fin 3 => p v c < p v a)).card) ↔
    cycC (code (p 0)) (code (p 1)) (code (p 2)) = true := by
  simp only [card_lt, cycC, majB, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def validB (n : ℕ) : Bool :=
  (List.finRange 4).all fun a => (List.finRange 4).all fun b => !(dig n a == dig n b) || a == b

def codes : List ℕ :=
  [27, 30, 39, 45, 54, 57, 75, 78, 99, 108, 114, 120, 135, 141, 147, 156, 177, 180, 198, 201,
    210, 216, 225, 228]

theorem codes_eq : codes = (List.range 256).filter validB := by decide +kernel

theorem code_mem (σ : Equiv.Perm (Fin 4)) : code σ ∈ codes := by
  rw [codes_eq, List.mem_filter, List.mem_range]
  refine ⟨?_, ?_⟩
  · have h0 := (σ 0).isLt; have h1 := (σ 1).isLt; have h2 := (σ 2).isLt; have h3 := (σ 3).isLt
    simp only [code]; omega
  · simp only [validB, List.all_eq_true, List.mem_finRange, true_implies, dig_code,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    intro a b
    by_cases h : a = b
    · exact Or.inr h
    · exact Or.inl fun h' => h (σ.injective (Fin.ext h'))

theorem code_inj {σ τ : Equiv.Perm (Fin 4)} (h : code σ = code τ) : σ = τ := by
  ext a
  rw [← dig_code σ a, ← dig_code τ a, h]

def idx (σ : Equiv.Perm (Fin 4)) : ℕ := codes.idxOf (code σ)

theorem idx_lt (σ : Equiv.Perm (Fin 4)) : idx σ < 24 :=
  List.idxOf_lt_length_of_mem (code_mem σ)

theorem getD_idx (σ : Equiv.Perm (Fin 4)) : codes.getD (idx σ) 0 = code σ := by
  rw [List.getD_eq_getElem _ _ (idx_lt σ)]
  exact List.getElem_idxOf _

/-- Bit `z*576+v*24+w` is set iff `z<v<w` and the rankings `codes[z], codes[v], codes[w]`
have a majority cycle (checked in `B_spec`). -/
def Tbig : ℕ := 77689149239981128100036028015148267244483385730772330555034983160893523170898042418028976239293224073058990619922383089370321196861649641844847401143641114980160937325781440930814519179451039399454082380278728461599942184736881819584149809863273241863245920448483212231474594868949910615224838682573612352083666263748132050646004182712347825252257544616081203170904420002572948460475348797842976659825767802159495933559447989287001489486721984409127735218833962052091395442520543478827301005748175994122119307401664533217006515286155134126805882129164082627266687552322926679012813976188577748281870503253162356446979001127102662313999307533157371014467441181279149555611656166749873419222734452487668036764609759427480441296383453686071613156894056628770992936183026108713821207286306145125543143143407789897360224876226477656252549386806835295447487089070561557753290892963423308938320827197595622317435775634996853371997463847685147531237399120710289796241439386367259862378134079795673307055298460687849845435930272892139346372720228413663434559840150709087418856596437173536343546871896268823993801813714455576397256459935878312387250381626359545888641458216644247791893068515430133743738738599003251923488334098624683650298883136175481735463595492971322550588248092384203006011639834917795674620398037112084839808251706880546975735762187290580193738721618195506761397311556804294072646160123376468942151738242024191074080989346764200118930394987776116680811217048188263643963929652034363897892117103223795194585160347295883665344485105726334843506179961443163358328315374724405306923507007133673059356863367991986252605989624961859395656803882748718028884479780409233527120801131159044946335958724391777973771079508088516895546462162430014307967532289740121306670534058891445900310452995782326919751544135898339318517330476784865495645576601613701871063372416072900017396383741021123367661217440763155551745388782134236987713010188334115916912444248304821101468431117672257141513133135202029633831856875999528554164756507313670131541752375478592420940475954929104283420803414322724300918069830781653102289359644064333045782858321782629378290396271038578946676809014820856062195737611231786293420780072416133053443256289771147174358105637859578773324360071625238396938894976203309410245992108129042023004776080286598746878225692495145559736868845020411259774317435376020733300915690315722070629557963230764142931031817625631635241908785776985690916530458627372293128846623289625943703459464905409447174325257661430755570019150678141991386706971351897332304920336457407138434972066356829309810296199094057355170621776010188915076793160225661861863919364131224974671580716559719539348711924052620799484442033076836577128522603947340031715289398707316208173045801781177468111074340935352495978802879545552293974748029858302064810937694997232246864822084244028294462804912422977066924739830017459487960322203066385668703738830944708114124722348486091518563676499556555889863727922348554511332345873730014111226560391744232444190995736869884184969646919275425325708286533261879209413995602602105479768844249783041767642765130130114038752039062334971990487676621704099557154193917994604254458538086284018535924154189958147907359188736913147816407499310419559977775005236627643283027757007241198535821904588361694878129511304690287717369843686628210807579560619136592213629803763765720029161145045063466523801338320927829132060735613548044790792192

def B (z v w : ℕ) : Bool := Tbig.testBit (z * 576 + v * 24 + w)

theorem B_check : (List.range 24).all (fun z => (List.range 24).all fun v =>
    (List.range 24).all fun w => !(decide (z < v) && decide (v < w)) ||
      (B z v w == cycC (codes.getD z 0) (codes.getD v 0) (codes.getD w 0))) = true := by
  decide +kernel

theorem B_spec {z v w : ℕ} (hz : z < v) (hv : v < w) (hw : w < 24) :
    B z v w = cycC (codes.getD z 0) (codes.getD v 0) (codes.getD w 0) := by
  have := B_check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at this
  rcases this z (by omega) v (by omega) w hw with (h | h) | h
  · exact absurd hz h
  · exact absurd hv h
  · exact h

/-- No `k` elements of `l` extend `ch` with every triple avoiding `B`. -/
def noSet3 (B : ℕ → ℕ → ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k + 1, ch, l => l.all fun v =>
      noSet3 B k (v :: ch) (l.filter fun w => v < w && ch.all fun z => !B z v w)

theorem noSet3_spec (B : ℕ → ℕ → ℕ → Bool) (k : ℕ) : ∀ (ch l : List ℕ) (s : Finset ℕ),
    noSet3 B k ch l = true → #s = k → (∀ x ∈ s, x ∈ l) →
    (∀ z ∈ ch, ∀ x ∈ s, ∀ y ∈ s, x < y → B z x y = false) →
    (∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, x < y → y < w → B x y w = false) → False := by
  induction k with
  | zero => intro ch l s h; simp [noSet3] at h
  | succ k ih =>
    intro ch l s h hs hl h2 h3
    have hne : s.Nonempty := card_pos.mp (by omega)
    set v := s.min' hne
    have hv : v ∈ s := min'_mem s hne
    have hmin : ∀ x ∈ s.erase v, v < x := fun x hx =>
      lt_of_le_of_ne (min'_le s x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
    have h' := List.all_eq_true.mp h v (hl v hv)
    refine ih _ _ (s.erase v) h' (by rw [card_erase_of_mem hv, hs]; rfl) ?_ ?_ ?_
    · intro x hx
      have hxs := mem_of_mem_erase hx
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true']
      exact ⟨hl x hxs, hmin x hx, fun z hz => h2 z hz v hv x hxs (hmin x hx)⟩
    · intro z hz x hx y hy hxy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h3 _ hv x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (hmin x hx) hxy
      · exact h2 z hz x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    · intro x hx y hy w hw
      exact h3 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) w (mem_of_mem_erase hw)

theorem search : noSet3 B 10 [] (List.range 24) = true := by decide +kernel

noncomputable def mkP (f : Fin 4 → Fin 4) (h : Function.Injective f) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective f h.bijective_of_finite

noncomputable def L9 : List (Equiv.Perm (Fin 4)) :=
  [mkP ![1, 3, 0, 2] (by decide), mkP ![2, 0, 3, 1] (by decide), mkP ![3, 0, 2, 1] (by decide),
   mkP ![2, 3, 0, 1] (by decide), mkP ![3, 2, 0, 1] (by decide), mkP ![2, 1, 3, 0] (by decide),
   mkP ![3, 1, 2, 0] (by decide), mkP ![2, 3, 1, 0] (by decide), mkP ![3, 2, 1, 0] (by decide)]

def codes9 : List ℕ := [141, 114, 99, 78, 75, 54, 39, 30, 27]

theorem L9_codes : L9.map code = codes9 := by decide +kernel

theorem codes9_nodup : codes9.Nodup := by decide +kernel

theorem check9 : codes9.all (fun x => codes9.all fun y => codes9.all fun z => !cycC x y z) = true := by
  decide +kernel

end Fish

open Fish in
theorem solution :
    (∀ D : Finset (Equiv.Perm (Fin 4)),
      (∀ p : Fin 3 → Equiv.Perm (Fin 4), (∀ v, p v ∈ D) →
        ¬ ∃ a b c : Fin 4,
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v a < p v b)).card ∧
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v b < p v c)).card ∧
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v c < p v a)).card) →
      D.card ≤ 9) ∧
    ∃ D : Finset (Equiv.Perm (Fin 4)), D.card = 9 ∧
      ∀ p : Fin 3 → Equiv.Perm (Fin 4), (∀ v, p v ∈ D) →
        ¬ ∃ a b c : Fin 4,
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v a < p v b)).card ∧
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v b < p v c)).card ∧
          2 ≤ (Finset.univ.filter (fun v : Fin 3 => p v c < p v a)).card := by
  refine ⟨fun D hD => ?_, ⟨L9.toFinset, ?_, ?_⟩⟩
  · by_contra hlt
    have hinj : Set.InjOn idx D := fun σ _ τ _ h => code_inj (by rw [← getD_idx σ, ← getD_idx τ, h])
    have hcard : (D.image idx).card = D.card := card_image_of_injOn hinj
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show 10 ≤ (D.image idx).card by omega)
    refine noSet3_spec B 10 [] (List.range 24) t search htc ?_ (by simp) ?_
    · intro x hx
      obtain ⟨σ, -, rfl⟩ := mem_image.mp (hts hx)
      exact List.mem_range.mpr (idx_lt σ)
    · intro x hx y hy w hw hxy hyw
      obtain ⟨σ, hσ, rfl⟩ := mem_image.mp (hts hx)
      obtain ⟨τ, hτ, rfl⟩ := mem_image.mp (hts hy)
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp (hts hw)
      rw [B_spec hxy hyw (idx_lt ρ), getD_idx, getD_idx, getD_idx]
      cases hc : cycC (code σ) (code τ) (code ρ)
      · rfl
      · exfalso
        refine hD ![σ, τ, ρ] (fun v => by fin_cases v <;> assumption) ((cyc_iff _).mpr ?_)
        simpa using hc
  · rw [List.toFinset_card_of_nodup (List.Nodup.of_map code (L9_codes ▸ codes9_nodup))]
    rfl
  · intro p hp hcyc
    have hm : ∀ v, code (p v) ∈ codes9 := fun v => by
      rw [← L9_codes]; exact List.mem_map_of_mem (List.mem_toFinset.mp (hp v))
    have h := List.all_eq_true.mp check9 _ (hm 0)
    have h := List.all_eq_true.mp h _ (hm 1)
    have h := List.all_eq_true.mp h _ (hm 2)
    rw [(cyc_iff p).mp hcyc] at h
    exact absurd h (by decide)
