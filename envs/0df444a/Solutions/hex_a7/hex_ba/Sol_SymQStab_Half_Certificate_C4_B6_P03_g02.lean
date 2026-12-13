-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:41.286898+00:00
-- url     : https://prove2.me/submissions/5e9dab0a-f373-4ee6-bdeb-eac4fec055d5

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B6_sub_77_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45587033 45587033) (.lf 42934340 53864946)) (.spT (.lf 45555874 45555874) (.lf 42934340 53823018))) (.spT (.lf 45510623 45510623) (.lf 42934340 53739162))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 45453009 45453009) (.lf 42934340 53634342)) (.spT (.lf 45398432 45398432) (.lf 42934340 53550486))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p2 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45346813 45346813) (.lf 42934340 53445666)) (.spT (.lf 45298077 45298077) (.lf 42955304 53361809))) (.spC (.spT (.lf 45252151 45252151) (.lf 42955284 53277974)) (.spT (.lf 45208967 45208967) (.lf 42976268 53194036)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p3 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45168458 45168458) (.lf 42976186 53110415)) (.spT (.lf 45130560 45130560) (.lf 42997171 53047462))) (.spC (.spT (.lf 45095211 45095211) (.lf 42997171 52963483)) (.spT (.lf 45062353 45062353) (.lf 43018176 52900468)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p4 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45031929 45031929) (.lf 43039170 52837381)) (.spT (.lf 45003883 45003883) (.lf 43060186 52753320))) (.spC (.spT (.lf 44978164 44978164) (.lf 43102278 52711248)) (.spT (.lf 44954720 44954720) (.lf 43123324 52648110)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p5 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44933503 44933503) (.lf 43143448 52584800)) (.spT (.lf 44914466 44914466) (.lf 43185601 52542647))) (.spC (.spT (.lf 44897562 44897562) (.lf 43206678 52479336)) (.spT (.lf 44882750 44882750) (.lf 43248913 52437100)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p6 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44869987 44869987) (.lf 43269969 52394886)) (.spT (.lf 44859231 44859231) (.lf 43312245 52352609))) (.spC (.spT (.lf 38104596 46044181) (.lf 43354563 52310271)) (.spT (.lf 38141826 45995700) (.lf 43396922 52267911)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p7 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38179093 45968349) (.lf 43439324 52246689)) (.spT (.lf 38216396 45919773) (.lf 43481766 52204247))) (.spC (.spT (.lf 38253735 45892391) (.lf 43524249 52183005)) (.spT (.lf 38291110 45843720) (.lf 43566774 52140480)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_77_p8 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38328522 45816243) (.lf 43609341 52119156)) (.spT (.lf 38384695 45785702) (.lf 43673253 52097852))) (.spC (.spT (.lf 38422189 45758242) (.lf 43715913 52076558)) (.spT (.lf 38459729 45730713) (.lf 43758625 52055202)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_77 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45587033 45587033) (.lf 42934340 53864946)) (.spT (.lf 45555874 45555874) (.lf 42934340 53823018))) (.spT (.lf 45510623 45510623) (.lf 42934340 53739162))) (.spC (.spT (.lf 45453009 45453009) (.lf 42934340 53634342)) (.spT (.lf 45398432 45398432) (.lf 42934340 53550486)))) (.spC (.spC (.spT (.lf 45346813 45346813) (.lf 42934340 53445666)) (.spT (.lf 45298077 45298077) (.lf 42955304 53361809))) (.spC (.spT (.lf 45252151 45252151) (.lf 42955284 53277974)) (.spT (.lf 45208967 45208967) (.lf 42976268 53194036))))) (.spC (.spC (.spC (.spT (.lf 45168458 45168458) (.lf 42976186 53110415)) (.spT (.lf 45130560 45130560) (.lf 42997171 53047462))) (.spC (.spT (.lf 45095211 45095211) (.lf 42997171 52963483)) (.spT (.lf 45062353 45062353) (.lf 43018176 52900468)))) (.spC (.spC (.spT (.lf 45031929 45031929) (.lf 43039170 52837381)) (.spT (.lf 45003883 45003883) (.lf 43060186 52753320))) (.spC (.spT (.lf 44978164 44978164) (.lf 43102278 52711248)) (.spT (.lf 44954720 44954720) (.lf 43123324 52648110)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44933503 44933503) (.lf 43143448 52584800)) (.spT (.lf 44914466 44914466) (.lf 43185601 52542647))) (.spC (.spT (.lf 44897562 44897562) (.lf 43206678 52479336)) (.spT (.lf 44882750 44882750) (.lf 43248913 52437100)))) (.spC (.spC (.spT (.lf 44869987 44869987) (.lf 43269969 52394886)) (.spT (.lf 44859231 44859231) (.lf 43312245 52352609))) (.spC (.spT (.lf 38104596 46044181) (.lf 43354563 52310271)) (.spT (.lf 38141826 45995700) (.lf 43396922 52267911))))) (.spC (.spC (.spC (.spT (.lf 38179093 45968349) (.lf 43439324 52246689)) (.spT (.lf 38216396 45919773) (.lf 43481766 52204247))) (.spC (.spT (.lf 38253735 45892391) (.lf 43524249 52183005)) (.spT (.lf 38291110 45843720) (.lf 43566774 52140480)))) (.spC (.spC (.spT (.lf 38328522 45816243) (.lf 43609341 52119156)) (.spT (.lf 38384695 45785702) (.lf 43673253 52097852))) (.spC (.spT (.lf 38422189 45758242) (.lf 43715913 52076558)) (.spT (.lf 38459729 45730713) (.lf 43758625 52055202))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B6_sub_77_p0 c4_B6_sub_77_p1) c4_B6_sub_77_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B6_sub_77_p3 c4_B6_sub_77_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B6_sub_77_p5 c4_B6_sub_77_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B6_sub_77_p7 c4_B6_sub_77_p8)))

private theorem c4_B6_sub_78_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62642705 78253455) (.lf 72236633 90669126)) (.spT (.lf 62765174 78087956) (.lf 72377858 90527901))) (.spC (.spT (.lf 62918529 77916095) (.lf 72554701 90386434)) (.spT (.lf 62757566 78033839) (.lf 72696547 90244587)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_78_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62910428 77897049) (.lf 72873618 90137539)) (.spT (.lf 63064243 77795851) (.lf 73051793 90066269))) (.spC (.spT (.lf 63249485 77688172) (.lf 73266372 89994633)) (.spT (.lf 63404129 77586429) (.lf 73445507 89922979)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_78_p2 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63619231 77506733) (.lf 73694675 89885136)) (.spT (.lf 63805889 77434379) (.lf 73910894 89849099))) (.spC (.spT (.lf 64024250 77391786) (.lf 74163837 89848993)) (.spT (.lf 63952710 77349145) (.lf 74417699 89848993)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_78_p3 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64171784 77342469) (.lf 74672621 89885136)) (.spT (.lf 64391550 77299515) (.lf 74928349 89885136))) (.spC (.spT (.lf 64643358 77323434) (.lf 75221362 89958272)) (.spT (.lf 64864631 77316969) (.lf 75478843 89995056)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_78 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 62642705 78253455) (.lf 72236633 90669126)) (.spT (.lf 62765174 78087956) (.lf 72377858 90527901))) (.spC (.spT (.lf 62918529 77916095) (.lf 72554701 90386434)) (.spT (.lf 62757566 78033839) (.lf 72696547 90244587)))) (.spC (.spC (.spT (.lf 62910428 77897049) (.lf 72873618 90137539)) (.spT (.lf 63064243 77795851) (.lf 73051793 90066269))) (.spC (.spT (.lf 63249485 77688172) (.lf 73266372 89994633)) (.spT (.lf 63404129 77586429) (.lf 73445507 89922979))))) (.spC (.spC (.spC (.spT (.lf 63619231 77506733) (.lf 73694675 89885136)) (.spT (.lf 63805889 77434379) (.lf 73910894 89849099))) (.spC (.spT (.lf 64024250 77391786) (.lf 74163837 89848993)) (.spT (.lf 63952710 77349145) (.lf 74417699 89848993)))) (.spC (.spC (.spT (.lf 64171784 77342469) (.lf 74672621 89885136)) (.spT (.lf 64391550 77299515) (.lf 74928349 89885136))) (.spC (.spT (.lf 64643358 77323434) (.lf 75221362 89958272)) (.spT (.lf 64864631 77316969) (.lf 75478843 89995056)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B6_sub_78_p0 c4_B6_sub_78_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B6_sub_78_p2 c4_B6_sub_78_p3))

private theorem c4_B6_sub_79_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 111373305 139913272) (.lf 130787001 164435834)) (.spT (.lf 112137258 139616902) (.lf 131684119 164307675))) (.spC (.spT (.lf 112905878 139705710) (.lf 132586719 164306761)) (.spT (.lf 113791414 139903737) (.lf 133626615 164436748)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_79_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 114263073 139880966) (.lf 134798833 164629189)) (.spT (.lf 115270289 139926865) (.lf 135987070 164893241))) (.spC (.spT (.lf 116174422 140129722) (.lf 137053696 165291924)) (.spT (.lf 117315625 140286441) (.lf 138400000 165695815)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_79 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 111373305 139913272) (.lf 130787001 164435834)) (.spT (.lf 112137258 139616902) (.lf 131684119 164307675))) (.spC (.spT (.lf 112905878 139705710) (.lf 132586719 164306761)) (.spT (.lf 113791414 139903737) (.lf 133626615 164436748)))) (.spC (.spC (.spT (.lf 114263073 139880966) (.lf 134798833 164629189)) (.spT (.lf 115270289 139926865) (.lf 135987070 164893241))) (.spC (.spT (.lf 116174422 140129722) (.lf 137053696 165291924)) (.spT (.lf 117315625 140286441) (.lf 138400000 165695815))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B6_sub_79_p0 c4_B6_sub_79_p1)

private theorem c4_B6_sub_80_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 208652055 262923802) (.lf 208652055 262923802)) (.lf 247291325 312188871)) (.spT (.spC (.lf 212561709 263716403) (.lf 212561709 263716403)) (.lf 251924989 312920502))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_80_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 216533544 264519651) (.lf 216533544 264519651)) (.lf 256632349 314643156)) (.spT (.spC (.lf 220804423 266071799) (.lf 220804423 266071799)) (.lf 261694131 316161691))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_80 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 208652055 262923802) (.lf 208652055 262923802)) (.lf 247291325 312188871)) (.spT (.spC (.lf 212561709 263716403) (.lf 212561709 263716403)) (.lf 251924989 312920502))) (.spC (.spT (.spC (.lf 216533544 264519651) (.lf 216533544 264519651)) (.lf 256632349 314643156)) (.spT (.spC (.lf 220804423 266071799) (.lf 220804423 266071799)) (.lf 261694131 316161691)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B6_sub_80_p0 c4_B6_sub_80_p1)

theorem c4_B6_sub_81 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403139566 509479779) (.lf 403139566 509479779)) (.lf 553732304 706840448)) (.spT (.spC (.lf 420173527 515162735) (.lf 420173527 515162735)) (.lf 575793352 713578012))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_82 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 700608453 900826863) (.lf 773085190 998217478)) (.spT (.lf 729858508 909914973) (.lf 805361112 1007439170))) (.spC (.lf 1074725601 1383820827) (.lf 1074725601 1383820827))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_83 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1341314490 1756528832) (.lf 1593527470 2111919851)) (.lf 1935391224 2612781195)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45587033 45587033) (.lf 42934340 53864946)) (.spT (.lf 45555874 45555874) (.lf 42934340 53823018))) (.spT (.lf 45510623 45510623) (.lf 42934340 53739162))) (.spC (.spT (.lf 45453009 45453009) (.lf 42934340 53634342)) (.spT (.lf 45398432 45398432) (.lf 42934340 53550486)))) (.spC (.spC (.spT (.lf 45346813 45346813) (.lf 42934340 53445666)) (.spT (.lf 45298077 45298077) (.lf 42955304 53361809))) (.spC (.spT (.lf 45252151 45252151) (.lf 42955284 53277974)) (.spT (.lf 45208967 45208967) (.lf 42976268 53194036))))) (.spC (.spC (.spC (.spT (.lf 45168458 45168458) (.lf 42976186 53110415)) (.spT (.lf 45130560 45130560) (.lf 42997171 53047462))) (.spC (.spT (.lf 45095211 45095211) (.lf 42997171 52963483)) (.spT (.lf 45062353 45062353) (.lf 43018176 52900468)))) (.spC (.spC (.spT (.lf 45031929 45031929) (.lf 43039170 52837381)) (.spT (.lf 45003883 45003883) (.lf 43060186 52753320))) (.spC (.spT (.lf 44978164 44978164) (.lf 43102278 52711248)) (.spT (.lf 44954720 44954720) (.lf 43123324 52648110)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44933503 44933503) (.lf 43143448 52584800)) (.spT (.lf 44914466 44914466) (.lf 43185601 52542647))) (.spC (.spT (.lf 44897562 44897562) (.lf 43206678 52479336)) (.spT (.lf 44882750 44882750) (.lf 43248913 52437100)))) (.spC (.spC (.spT (.lf 44869987 44869987) (.lf 43269969 52394886)) (.spT (.lf 44859231 44859231) (.lf 43312245 52352609))) (.spC (.spT (.lf 38104596 46044181) (.lf 43354563 52310271)) (.spT (.lf 38141826 45995700) (.lf 43396922 52267911))))) (.spC (.spC (.spC (.spT (.lf 38179093 45968349) (.lf 43439324 52246689)) (.spT (.lf 38216396 45919773) (.lf 43481766 52204247))) (.spC (.spT (.lf 38253735 45892391) (.lf 43524249 52183005)) (.spT (.lf 38291110 45843720) (.lf 43566774 52140480)))) (.spC (.spC (.spT (.lf 38328522 45816243) (.lf 43609341 52119156)) (.spT (.lf 38384695 45785702) (.lf 43673253 52097852))) (.spC (.spT (.lf 38422189 45758242) (.lf 43715913 52076558)) (.spT (.lf 38459729 45730713) (.lf 43758625 52055202))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 62642705 78253455) (.lf 72236633 90669126)) (.spT (.lf 62765174 78087956) (.lf 72377858 90527901))) (.spC (.spT (.lf 62918529 77916095) (.lf 72554701 90386434)) (.spT (.lf 62757566 78033839) (.lf 72696547 90244587)))) (.spC (.spC (.spT (.lf 62910428 77897049) (.lf 72873618 90137539)) (.spT (.lf 63064243 77795851) (.lf 73051793 90066269))) (.spC (.spT (.lf 63249485 77688172) (.lf 73266372 89994633)) (.spT (.lf 63404129 77586429) (.lf 73445507 89922979))))) (.spC (.spC (.spC (.spT (.lf 63619231 77506733) (.lf 73694675 89885136)) (.spT (.lf 63805889 77434379) (.lf 73910894 89849099))) (.spC (.spT (.lf 64024250 77391786) (.lf 74163837 89848993)) (.spT (.lf 63952710 77349145) (.lf 74417699 89848993)))) (.spC (.spC (.spT (.lf 64171784 77342469) (.lf 74672621 89885136)) (.spT (.lf 64391550 77299515) (.lf 74928349 89885136))) (.spC (.spT (.lf 64643358 77323434) (.lf 75221362 89958272)) (.spT (.lf 64864631 77316969) (.lf 75478843 89995056)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 111373305 139913272) (.lf 130787001 164435834)) (.spT (.lf 112137258 139616902) (.lf 131684119 164307675))) (.spC (.spT (.lf 112905878 139705710) (.lf 132586719 164306761)) (.spT (.lf 113791414 139903737) (.lf 133626615 164436748)))) (.spC (.spC (.spT (.lf 114263073 139880966) (.lf 134798833 164629189)) (.spT (.lf 115270289 139926865) (.lf 135987070 164893241))) (.spC (.spT (.lf 116174422 140129722) (.lf 137053696 165291924)) (.spT (.lf 117315625 140286441) (.lf 138400000 165695815))))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 208652055 262923802) (.lf 208652055 262923802)) (.lf 247291325 312188871)) (.spT (.spC (.lf 212561709 263716403) (.lf 212561709 263716403)) (.lf 251924989 312920502))) (.spC (.spT (.spC (.lf 216533544 264519651) (.lf 216533544 264519651)) (.lf 256632349 314643156)) (.spT (.spC (.lf 220804423 266071799) (.lf 220804423 266071799)) (.lf 261694131 316161691)))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403139566 509479779) (.lf 403139566 509479779)) (.lf 553732304 706840448)) (.spT (.spC (.lf 420173527 515162735) (.lf 420173527 515162735)) (.lf 575793352 713578012))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 700608453 900826863) (.lf 773085190 998217478)) (.spT (.lf 729858508 909914973) (.lf 805361112 1007439170))) (.spC (.lf 1074725601 1383820827) (.lf 1074725601 1383820827))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1341314490 1756528832) (.lf 1593527470 2111919851)) (.lf 1935391224 2612781195)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B6_sub_77, c4_B6_sub_78, c4_B6_sub_79, c4_B6_sub_80, c4_B6_sub_81, c4_B6_sub_82, c4_B6_sub_83, c4_B6_bot_s1_3⟩
